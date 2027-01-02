(* Well-formedness of a translated program.

   This is not type checking: it asks only whether the program is a
   meaningful core term at all. A-normal form needs no check, since Core
   cannot represent anything else. What remains:

   - every variable is bound, by a declaration, a parameter, a let, a let
     rec, a leto, or a pattern;
   - every type variable is bound, by a pred's parameters, a polymorphic
     function or prim, or a forall;
   - every row is well keyed: no two fields answer the same name or the same
     position (Paper B Defn. 3.1);
   - every predicate a type names is declared, with as many arguments as it
     has parameters;
   - no two declarations share a name.

   Every problem found is returned, not just the first, so one run of the
   front end shows all of them. *)

open Core

module S = Set.Make (String)
module M = Map.Make (String)

let well_keyed keys =
  Row.well_keyed keys

let check (p : program) : string list =
  let errors = ref [] in
  let err fmt = Printf.ksprintf (fun s -> errors := s :: !errors) fmt in
  let arity =
    List.fold_left (fun m -> function Pred { name; params; _ } -> M.add name (List.length params) m | _ -> m) M.empty p
  in
  let globals = List.map decl_name p in
  let rec dups seen = function
    | [] -> ()
    | n :: rest ->
        if S.mem n seen then err "%s is declared twice" n;
        dups (S.add n seen) rest
  in
  dups S.empty globals;
  let globals = S.of_list globals in
  let add_all scope xs = List.fold_left (fun s x -> S.add x s) scope xs in
  (* [tvs] is the set of type variables in scope. *)
  let rec ty where tvs = function
    | Top | Bot | Base _ | Lit _ | Token _ -> ()
    | Row { fields; _ } ->
        if not (well_keyed (List.map (fun (f : field) -> f.key) fields)) then
          err "%s: a row type has two fields answering the same key" where;
        List.iter (fun (f : field) -> ty where tvs f.ty) fields
    | Arrow (ps, r) -> List.iter (ty where tvs) ps; ty where tvs r
    | And (a, b) | Or (a, b) -> ty where tvs a; ty where tvs b
    | Not a -> ty where tvs a
    | Pred (n, args) -> (
        List.iter (ty where tvs) args;
        match M.find_opt n arity with
        | None -> err "%s: type %s is not declared" where n
        | Some k when k <> List.length args -> err "%s: type %s takes %d arguments, given %d" where n k (List.length args)
        | Some _ -> ())
    | TVar v -> if not (S.mem v tvs) then err "%s: type variable '%s is not bound" where v
    | Forall (vs, t) -> ty where (add_all tvs vs) t
  in
  let rec value where tvs scope = function
    | Var x -> if not (S.mem x scope) then err "%s: %s is not bound" where x
    | Num _ | Str _ | Bool _ | Null | Undefined -> ()
    | Lam l -> lam where tvs scope l
  and lam where tvs scope l =
    let tvs = add_all tvs l.tparams in
    List.iter (fun (_, t) -> ty where tvs t) l.params;
    ty where tvs l.ret;
    expr where tvs (add_all scope (List.map fst l.params)) l.body
  and expr where tvs scope = function
    | Val v | Raise v | RaiseTE v -> value where tvs scope v
    | App (f, args) | AppSpread (f, args) -> List.iter (value where tvs scope) (f :: args)
    | Let (x, rhs, body) | Leto (x, rhs, body) ->
        expr where tvs scope rhs;
        expr where tvs (S.add x scope) body
    | LetRec (binds, body) ->
        let scope = List.fold_left (fun s (f, _, _) -> S.add f s) scope binds in
        List.iter (fun (_, t, l) -> ty where tvs t; lam where tvs scope l) binds;
        expr where tvs scope body
    | New (_, inits) ->
        if not (well_keyed (List.map (fun i -> i.ikey) inits)) then
          err "%s: a row has two fields answering the same key" where;
        List.iter (fun i -> ty where tvs i.ity; value where tvs scope i.ivalue) inits
    | NewWith (c, tys, args, inits) ->
        if not (S.mem c scope) then err "%s: %s is not defined" where c;
        if not (well_keyed (List.map (fun i -> i.ikey) inits)) then
          err "%s: a row has two fields answering the same key" where;
        List.iter (ty where tvs) tys;
        List.iter (value where tvs scope) args;
        List.iter (fun i -> ty where tvs i.ity; value where tvs scope i.ivalue) inits
    | Read (v, _) -> value where tvs scope v
    | Write (v, _, w) -> value where tvs scope v; value where tvs scope w
    | Match (v, arms) ->
        value where tvs scope v;
        List.iter (fun (pat, body) -> expr where tvs (pattern where tvs scope pat) body) arms
    | Cast (t, v) -> ty where tvs t; value where tvs scope v
    | Poly (v, a, ts) ->
        value where tvs scope v;
        if S.mem a tvs then err "%s: type abstraction shadows %s" where a;
        List.iter (ty where (S.add a tvs)) ts
    | TApp (v, ts) -> value where tvs scope v; List.iter (ty where tvs) ts
  (* The scope inside an arm: the pattern's binders added. *)
  and pattern where tvs scope = function
    | PWild -> scope
    | PVar x -> S.add x scope
    | PType t -> ty where tvs t; scope
    | PTyped (x, t) -> ty where tvs t; S.add x scope
    | PFields (_, fs) ->
        if not (well_keyed (List.map fst fs)) then err "%s: a pattern names a key twice" where;
        List.fold_left (fun s (_, p) -> pattern where tvs s p) scope fs
  in
  List.iter
    (function
      | Pred { name; params; ty = t } -> ty ("pred " ^ name) (S.of_list params) t
      | Prim { name; tparams; params; rest; ret } ->
          let tvs = S.of_list tparams in
          List.iter (ty name tvs) params;
          Option.iter (ty name tvs) rest;
          ty name tvs ret
      | Global { name; ty = t; _ } -> ty name S.empty t
      | Fun { name; lam = l; _ } -> lam name S.empty globals l
      | Skipped { name; ty = t; _ } -> Option.iter (ty name S.empty) t
      | Class _ | Module _ -> ())
    p;
  List.rev !errors
