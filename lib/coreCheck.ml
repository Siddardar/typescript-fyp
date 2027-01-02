(* The core's type checker

   The bidirectional rules of main_named Fig. 4 and App. D.4, over the
   core's own types, with CoreSub's emptiness test as the one place subtyping
   is decided (Sub). Every binder in the core is annotated, so most forms
   synthesize; a checked position synthesizes, then asks for a subtype.

   The rules, as this file applies them:
   - Let: the bound term synthesizes A; x is bound at A & !TE, and the let
     passes A & TE on, so a let synthesizes (its body's type) | (A & TE).
   - Leto: x is bound at A | (UE & {0: !TE}_c).
   - Raise-UE: the payload is no TE, and the raise synthesizes Bot.
     Raise-TE: synthesizes TE & {0: A}_c.
   - Row (New): t & {k1: s1, ..., kn: sn}_c, each value checked against its
     declared s_i.
   - Row on a new library object (NewWith): the constructor primitive c is
     applied as App does, giving B, and the result is B & {k1: s1, ..., kn:
     sn}, open, as B's rows have members of their own. Adding fields is
     sound because the object is new: c is a library constructor, so no
     other value holds the object, and no type of it can be falsified by
     what is added. No k_i may be a key B's rows already say something
     about.
   - Read: the row is below {ro k: R}, and the read synthesizes R. Write: the
     row is below {mut k: W}, and the value checks against W.
   - Cast: the target is a discriminant type, and the cast synthesizes A & D.
   - Match: arm i is checked with its binders, and the scrutinee if it is a
     variable, at S & P_i & !(P_1 | ... | P_{i-1}) (Remark 4.3(4)); S & !(P_1 |
     ... | P_n) must be empty (Remark 4.3(2)).
   - Inst (TApp): instantiates a forall, with as many types as variables.

   Two departures, both for TypeScript's functions, which take several
   arguments: an application may leave out trailing arguments whose
   parameters admit undefined, which JavaScript passes for them, and a
   primitive may take a rest parameter. *)

open Core

exception Type_error of string

let fail fmt = Printf.ksprintf (fun s -> raise (Type_error s)) fmt
let show = CorePrint.show_ty

(* A variable's type, and for a primitive with a rest parameter, the rest's
   type. *)
type binding = { ty : ty; rest : ty option }

module Env = Map.Make (String)

(* [untyped]: functions skipped without even a signature. *)
(* [binders] records the type each let and leto binder gets, by the function
   it is in and its name, for the instrumented printer (CoreJs). *)
(* [constructors]: the primitives that build a new object with a library
   class's constructor, which NewWith may extend. *)
type ctx = {
  sub : CoreSub.ctx;
  untyped : string list;
  binders : (string * string, ty) Hashtbl.t;
  mutable fn : string;
  constructors : string list;
}

let record ctx x t = if x <> "_" then Hashtbl.add ctx.binders (ctx.fn, x) t

let te = Token te_token
let unit_ty = And (Token Row.Anon, Row { kind = Row.Closed; fields = [] })
let ue_row = And (Token ue_token, Row { kind = Row.Closed; fields = [ { key = ue_key; mode = Imm; ty = Not te } ] })
let is_empty ctx t = CoreSub.is_empty ctx.sub t
let sub ctx a b = CoreSub.sub ctx.sub a b

let expect ctx what a b =
  if not (sub ctx a b) then
    let hint =
      match a, b with
      | Pred (p, xs), Pred (q, ys) when p = q && List.length xs = List.length ys ->
          List.combine xs ys
          |> List.mapi (fun i (x, y) ->
                 match y with
                 | Arrow _ when x = Not te -> Some (Printf.sprintf " (type argument %d of %s lacks a callable signature)" (i + 1) p)
                 | _ -> None)
          |> List.find_map Fun.id |> Option.value ~default:""
      | _ -> ""
    in
    fail "%s: %s is not a subtype of %s%s" what (show a) (show b) hint

(* A & B, leaving out what adds nothing, so types in messages stay readable. *)
let meet ctx a b = if sub ctx a b then a else if sub ctx b a then b else And (a, b)
let join ctx a b = if sub ctx a b then b else if sub ctx b a then a else Or (a, b)

(* --- reading types -------------------------------------------------------- *)

let label = Row.show_label

(* The non-empty disjuncts of a type. *)
let disjuncts ctx t = CoreSub.dnf ctx.sub [] t |> List.filter (fun d -> not (CoreSub.disjunct_empty ctx.sub d))

(* Each disjunct's positive rows' fields. *)
let row_disjuncts ctx t =
  disjuncts ctx t |> List.map (fun (d : CoreSub.disjunct) -> List.concat_map (function CoreSub.ARow (_, fs) -> fs | _ -> []) d.pos)

(* The function type to apply: one that every case of t is below, such as
   (() -> Float) from (undefined | (() -> Float)) & !undefined. App's premise,
   t <: the arrow, is checked where it is used. *)
let as_arrow ?arity ctx t =
  let arrow_of (d : CoreSub.disjunct) =
    let arrows = List.filter_map (function CoreSub.AArrow (ps, r) -> Some (ps, r) | _ -> None) d.pos in
    match arity, arrows with
    | Some n, _ :: _ :: _ ->
        (* Never fall back to a different arity when checking an overload. *)
        (match List.filter (fun (ps, _) -> List.length ps = n) arrows with [a] -> Some a | _ -> None)
    | _, a :: _ -> Some a
    | _ -> None
  in
  match disjuncts ctx t with
  | [] -> None
  | d :: _ -> (
      match arrow_of d with
      | Some (ps, r) when sub ctx t (Arrow (ps, r)) -> Some (ps, r)
      | _ -> None)

(* The type a read of k synthesizes: in each case of t, the meet of what its
   rows say about k. The rule itself, t <: {ro k: R}, is then checked. *)
let read_type ctx t k =
  let field_in fields =
    match List.filter (fun (f : field) -> Row.answers f.key k) fields with
    | [] -> fail "%s may not have field %s" (show t) (label k)
    | fs -> CoreSub.conj (List.map (fun (f : field) -> f.ty) fs)
  in
  match row_disjuncts ctx t with
  | [] -> Bot
  | d :: ds -> List.fold_left (fun acc fs -> join ctx acc (field_in fs)) (field_in d) ds

(* The type a write to k must supply: the mut type of k, which every case of
   t must agree on, as a mut field is invariant. *)
let write_type ctx t k =
  let mut_in fields =
    List.find_map (fun (f : field) -> if f.mode = Mut && Row.answers f.key k then Some f.ty else None) fields
  in
  match List.find_map mut_in (row_disjuncts ctx t) with
  | Some w -> w
  | None -> fail "%s has no mut field %s" (show t) (label k)

(* --- discriminant types --------------------------------------------------- *)

let is_brand = function Row.Name k -> String.length k > 3 && String.sub k 0 3 = "is%" | _ -> false

(* What a run-time test can decide: tokens, base types, literals, and rows,
   closed under the connectives. A row's fields are read-only views, the form
   "row patterns demand" (Sec. 4.2): a test reads a field's contents, and
   cannot tell whether they are a value or a location. Only a brand, which is
   always immutable (New below), is an immutable field. A phantom field exists
   only in types, so no test can read it. *)
let rec discriminant ctx seen t =
  match t with
  | Top | Bot | Base _ | Lit _ | Token _ -> true
  | Row { fields; _ } ->
      List.for_all
        (fun (f : field) ->
          (f.mode = Ro || (f.mode = Imm && is_brand f.key)) && (not (CoreSub.phantom f.key)) && discriminant ctx seen f.ty)
        fields
  | And (a, b) | Or (a, b) -> discriminant ctx seen a && discriminant ctx seen b
  | Not a -> discriminant ctx seen a
  | Pred (n, args) -> List.mem n seen || discriminant ctx (n :: seen) (CoreSub.unfold ctx.sub n args)
  | Arrow _ | Forall _ | TVar _ -> false

(* Brands (main_named App. C.4). A class's instances carry a brand field,
   is%C: tok(C), and a test of the brand narrows to the class's type C: "the
   downcast is the narrowing". That holds because C's token is generative and
   every row built with the brand is checked against C where it is built
   (New below); its brand is immutable and its other fields keep their types,
   so it stays in C. A generic class's type needs its arguments, which a
   brand does not carry, so only classes without parameters narrow this way. *)
let brands (fields : field list) =
  List.filter_map
    (fun (f : field) ->
      match (f.key, f.ty) with
      | Row.Name k, Token (Row.Tok c) when String.length k > 3 && String.sub k 0 3 = "is%" && String.sub k 3 (String.length k - 3) = c -> Some c
      | _ -> None)
    fields

let branded_class ctx c = match Hashtbl.find_opt ctx.sub.CoreSub.preds c with Some ([], _) -> true | _ -> false

(* What a test of d tells: d, and the class of each brand it tests. *)
let narrowing ctx d =
  match d with
  | Row { fields; _ } -> List.fold_left (fun acc c -> if branded_class ctx c then And (acc, Pred (c, [])) else acc) d (brands fields)
  | _ -> d

(* Rule 5.1: a test reads a mut field "only through its declared type, never
   its contents" (Remark 4.3). The test of a field's contents splits nothing
   unless the field is immutable; on a mut or read-only field, or one the
   scrutinee's type says nothing about, its outcome must follow from the
   field's type: every value of that type passes, or none does. Otherwise the
   checker and the run-time test disagree: the test reads what a write left
   there, and the checker the type the field was declared at. A brand is
   immutable wherever it is (New below). *)
let rec decided ctx seen a d =
  match d with
  | Row { fields; _ } ->
      List.iter
        (fun (f : field) ->
          if not (is_brand f.key) then
            List.iter
              (fun (dj : CoreSub.disjunct) ->
                let prim_or_fun = List.exists (function CoreSub.APrim _ | CoreSub.AArrow _ | CoreSub.AForall _ -> true | _ -> false) dj.pos in
                if not prim_or_fun then
                  let fs =
                    List.concat_map (function CoreSub.ARow (_, fs) -> fs | _ -> []) dj.pos
                    |> List.filter (fun (g : field) -> Row.answers g.key f.key)
                  in
                  let tys (gs : field list) = CoreSub.conj (List.map (fun (g : field) -> g.ty) gs) in
                  match List.filter (fun (g : field) -> g.mode = Imm) fs with
                  | [] ->
                      let w = if fs = [] then Not te else tys fs in
                      if not (sub ctx w f.ty || is_empty ctx (And (w, f.ty))) then
                        fail "the test of field %s reads contents of type %s, which it splits by %s: only an immutable field may be split (Rule 5.1)"
                          (label f.key) (show w) (show f.ty)
                  | imm -> decided ctx seen (tys imm) f.ty)
              (disjuncts ctx a))
        fields
  | And (x, y) | Or (x, y) ->
      decided ctx seen a x;
      decided ctx seen a y
  | Not x -> decided ctx seen a x
  | Pred (n, args) -> if not (List.mem n seen) then decided ctx (n :: seen) a (CoreSub.unfold ctx.sub n args)
  | _ -> ()

(* --- patterns ------------------------------------------------------------- *)

let rec pattern_ty = function
  | PWild | PVar _ -> Top
  | PType t | PTyped (_, t) -> t
  | PFields (tok, fs) ->
      let row = Row { kind = Row.Open; fields = List.map (fun (k, p) -> { key = k; mode = Ro; ty = pattern_ty p }) fs } in
      ( match tok with Some t -> And (Token t, row) | None -> row)

(* The binders of a pattern matched by a value of type t. *)
let rec binders ctx t p env =
  match p with
  | PWild | PType _ -> env
  | PVar x | PTyped (x, _) -> Env.add x { ty = t; rest = None } env
  | PFields (_, fs) ->
      List.fold_left (fun env (k, p) -> binders ctx (meet ctx (read_type ctx t k) (pattern_ty p)) p env) env fs

(* --- the rules ------------------------------------------------------------ *)

let rec value ctx env v : binding =
  match v with
  | Var x -> (
      match Env.find_opt x env with
      | Some b -> b
      | None when List.mem x ctx.untyped -> fail "uses %s, which the translation skipped without a signature" x
      | None -> fail "unbound variable %s" x)
  | Num n -> { ty = Lit (LNum n); rest = None }
  | Str s -> { ty = Lit (LStr s); rest = None }
  | Bool b -> { ty = Lit (LBool b); rest = None }
  | Null -> { ty = null_ty; rest = None }
  | Undefined -> { ty = undefined_ty; rest = None }
  | Lam l -> { ty = lam ctx env l; rest = None }

and value_ty ctx env v = (value ctx env v).ty

(* App: f's type is below (P1, ..., Pn) -> R, each argument checks against
   its P_i, a missing trailing one admits undefined, and the result is R. *)
and apply ctx env what (fb : binding) args =
  let ps, r = match as_arrow ~arity:(List.length args) ctx fb.ty with Some x -> x | None -> fail "%s is applied but has type %s" what (show fb.ty) in
  let n = List.length ps in
  List.iteri
    (fun i a ->
      match List.nth_opt ps i with
      | Some p -> check_value ctx env (Printf.sprintf "argument %d" (i + 1)) a p
      | None -> (
          match fb.rest with
          | Some rt -> check_value ctx env (Printf.sprintf "argument %d" (i + 1)) a rt
          | None -> fail "%d arguments given to a function of %d parameters" (List.length args) n))
    args;
  List.iteri (fun i p -> if i >= List.length args then expect ctx (Printf.sprintf "missing argument %d" (i + 1)) undefined_ty p) ps;
  r
and check_value ctx env what v t = expect ctx what (value_ty ctx env v) t

(* Lam: the body checks against the declared result, with the parameters
   bound. A polymorphic one is Poly's Λ around it. *)
and lam ctx env (l : lam) =
  let env' = List.fold_left (fun env (x, t) -> Env.add x { ty = t; rest = None } env) env l.params in
  expect ctx "the function's result" (expr ctx env' l.body).ty l.ret;
  let arrow = Arrow (List.map snd l.params, l.ret) in
  if l.tparams = [] then arrow else Forall (l.tparams, arrow)

and expr ctx env e : binding =
  let ty t = { ty = t; rest = None } in
  match e with
  | Val v -> value ctx env v
  | App (f, args) | AppSpread (f, args) -> ty (apply ctx env (CorePrint.show_value_atom f) (value ctx env f) args)
  | NewWith (c, tys, args, inits) ->
      if not (List.mem c ctx.constructors) then fail "%s is not a library constructor, so a row cannot be built on what it returns" c;
      let fb = if tys = [] then value ctx env (Var c) else expr ctx env (TApp (Var c, tys)) in
      let base = apply ctx env c fb args in
      List.iter (fun i -> check_value ctx env ("field " ^ label i.ikey) i.ivalue i.ity) inits;
      List.iter (fun i -> if is_brand i.ikey && i.imode <> Imm then fail "brand %s built %s" (label i.ikey) "not immutable") inits;
      List.iter
        (fun i ->
          if List.exists (List.exists (fun (f : field) -> Row.answers f.key i.ikey)) (row_disjuncts ctx base) then
            fail "field %s is added to a %s, which already has it" (label i.ikey) (show base))
        inits;
      let fields = List.map (fun i -> { key = i.ikey; mode = i.imode; ty = i.ity }) inits in
      let t = And (base, Row { kind = Row.Open; fields }) in
      List.iter
        (fun c -> if branded_class ctx c then expect ctx ("a row with the brand of " ^ c) t (Pred (c, [])))
        (brands fields);
      ty t
  | Let (x, e1, e2) ->
      let b1 = expr ctx env e1 in
      let escapes = And (b1.ty, te) in
      let none_escape = is_empty ctx escapes in
      let bound = if none_escape then b1.ty else And (b1.ty, Not te) in
      record ctx x bound;
      let b2 = expr ctx (Env.add x { b1 with ty = bound } env) e2 in
      if none_escape then ty b2.ty else ty (join ctx b2.ty escapes)
  | LetRec (binds, body) ->
      let env' = List.fold_left (fun env (x, t, _) -> Env.add x { ty = t; rest = None } env) env binds in
      List.iter (fun (x, t, l) -> expect ctx ("the recursive function " ^ x) (lam ctx env' l) t) binds;
      expr ctx env' body
  | New (tok, inits) ->
      List.iter (fun i -> check_value ctx env ("field " ^ label i.ikey) i.ivalue i.ity) inits;
      List.iter (fun i -> if is_brand i.ikey && i.imode <> Imm then fail "brand %s built %s" (label i.ikey) "not immutable") inits;
      let fields = List.map (fun i -> { key = i.ikey; mode = i.imode; ty = i.ity }) inits in
      let t = And (Token tok, Row { kind = Row.Closed; fields }) in
      List.iter
        (fun c -> if branded_class ctx c then expect ctx ("a row with the brand of " ^ c) t (Pred (c, [])))
        (brands fields);
      ty t
  | Read (v, k) ->
      let t = value_ty ctx env v in
      let r = read_type ctx t k in
      expect ctx ("reading " ^ label k) t (Row { kind = Row.Open; fields = [ { key = k; mode = Ro; ty = r } ] });
      ty r
  | Write (v1, k, v2) ->
      let t = value_ty ctx env v1 in
      let w = write_type ctx t k in
      expect ctx ("writing " ^ label k) t (Row { kind = Row.Open; fields = [ { key = k; mode = Mut; ty = w } ] });
      check_value ctx env ("the value written to " ^ label k) v2 w;
      ty unit_ty
  | Match (v, arms) ->
      let s = value_ty ctx env v in
      let missed, results =
        List.fold_left
          (fun (rest, results) (p, body) ->
            let d = pattern_ty p in
            decided ctx [] rest d;
            let here = meet ctx rest (narrowing ctx d) in
            let env = binders ctx here p env in
            let env = match v with Var x -> Env.add x { (Env.find x env) with ty = here } env | _ -> env in
            let result = (expr ctx env body).ty in
            (* A dead arm is still checked, but no value reaches it, and the
               scrutinee's type only shrinks as the program runs, so its
               result is no result of the match. *)
            let results = if is_empty ctx here then results else result :: results in
            (CoreSub.conj [ rest; Not d ], results))
          (s, []) arms
      in
      if not (is_empty ctx missed) then fail "the match misses values of type %s" (show missed);
      ty (match List.rev results with [] -> Bot | r :: rs -> List.fold_left (join ctx) r rs)
  | Cast (d, v) ->
      if not (discriminant ctx [] d) then fail "cast to %s, which is not a discriminant type" (show d);
      let a = value_ty ctx env v in
      decided ctx [] a d;
      ty (meet ctx a (narrowing ctx d))
  | Poly ((Var _ as v), a, ts) ->
      (* WF checks freshness. Abstract only a bound function, never a
         computation or a mutable reference. Inst uses the ordinary rules. *)
      let b = if ts = [] then value ctx env v else expr ctx env (TApp (v, ts)) in
      if b.rest <> None || as_arrow ctx b.ty = None then fail "type abstraction needs a fixed function value";
      ty (Forall ([a], b.ty))
  | Poly _ -> fail "type abstraction needs a bound variable"
  | TApp (v, tys) -> (
      let b = value ctx env v in
      (* A global function cell starts undefined. After a successful
         definedness test, (F | undefined) & !undefined is precisely F
         for a polymorphic function F. Keep all other refinements intact. *)
      let callable =
        match b.ty with
        | And (Or ((Forall _ as f), u), Not v) when u = undefined_ty && v = u -> f
        | And (Or (u, (Forall _ as f)), Not v) when u = undefined_ty && v = u -> f
        | t -> t
      in
      match callable with
      | Forall (vs, body) when List.length vs = List.length tys ->
          List.iter (fun t -> expect ctx "a type argument" t (Not te)) tys;
          let m = List.combine vs tys in
          { ty = CoreSub.subst m body; rest = Option.map (CoreSub.subst m) b.rest }
      | t -> fail "%s is instantiated with %d types but has type %s" (CorePrint.show_value_atom v) (List.length tys) (show t))
  | Raise v ->
      check_value ctx env "an untracked exception" v (Not te);
      ty Bot
  | RaiseTE v ->
      let t = value_ty ctx env v in
      ty (And (te, Row { kind = Row.Closed; fields = [ { key = ue_key; mode = Imm; ty = t } ] }))
  | Leto (x, e1, e2) ->
      let b1 = expr ctx env e1 in
      record ctx x (Or (b1.ty, ue_row));
      expr ctx (Env.add x { ty = Or (b1.ty, ue_row); rest = None } env) e2

(* --- programs ------------------------------------------------------------- *)

(* Whether the checker lets a cast or pattern test a value of type a against
   d: d is a discriminant type, and the test reads no field it may not
   (Rule 5.1). For test_runtime.ml, which checks the printed tests. *)
let test_allowed (p : program) a d =
  let ctx = { sub = CoreSub.make p; untyped = []; binders = Hashtbl.create 1; fn = ""; constructors = [] } in
  discriminant ctx [] d && match decided ctx [] a d with () -> true | exception Type_error _ -> false

type result = { name : string; src : src option; error : string option }

let globals (p : program) =
  List.fold_left
    (fun env d ->
      match d with
      | Prim { name; tparams; params; rest; ret; _ } ->
          let arrow = Arrow (params, ret) in
          Env.add name { ty = (if tparams = [] then arrow else Forall (tparams, arrow)); rest } env
      | Global { name; ty; _ } ->
          let cell = And (Token Row.Anon, Row { kind = Row.Closed; fields = [ { key = Row.Name "contents"; mode = Mut; ty } ] }) in
          Env.add name { ty = cell; rest = None } env
      | Fun { name; lam = l; _ } ->
          let arrow = Arrow (List.map snd l.params, l.ret) in
          Env.add name { ty = (if l.tparams = [] then arrow else Forall (l.tparams, arrow)); rest = None } env
      | Skipped { name; ty = Some t; _ } -> Env.add name { ty = t; rest = None } env
      | Skipped { ty = None; _ } | Pred _ | Class _ | Module _ -> env)
    Env.empty p

(* Checks each function of a program, and reports each one's first error, and
   the type of each let and leto binder: a table from the function's name and
   the binder's to its type. A binder whose name repeats in a function has a
   type for each, and the printer checks none of them. *)
exception Ill_formed of string list

let program_types (p : program) : result list * (string * string, ty) Hashtbl.t =
  (match CoreWf.check p with [] -> () | errors -> raise (Ill_formed errors));
  let untyped = List.filter_map (function Skipped { name; ty = None; _ } -> Some name | _ -> None) p in
  let constructors = List.filter_map (function Prim { name; host = Some (Construct _); _ } -> Some name | _ -> None) p in
  let ctx = { sub = CoreSub.make p; untyped; binders = Hashtbl.create 256; fn = ""; constructors } in
  let env = globals p in
  let results = List.filter_map
    (function
      | Fun { name; lam = l; src } ->
          ctx.fn <- name;
          let error =
            try
              ignore (lam ctx env l);
              None
            with
            | Type_error msg -> Some msg
            | Invalid_argument msg -> raise (Ill_formed [name ^ ": " ^ msg])
          in
          Some { name; src = Some src; error }
      | _ -> None)
    p
  in
  (results, ctx.binders)

let program (p : program) : result list = fst (program_types p)
