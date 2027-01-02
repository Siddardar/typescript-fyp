(* Emptiness and subtyping over the core's types

   The emptiness test of main_named Remark 4.3, over Core.ty directly:
   disjunctive normal form, then a test per disjunct, extended with what the
   core's types add:

   - tokens, separate from rows: a row type says nothing about the tag, and
     tok(C) is every row tagged C (Defn. 4.1). null and undefined are the
     bare rows of the tokens Null and Undefined (step 1 decision D2), so those
     two tokens carry no fields;
   - field modes. A field's contents are a value or a location (Defn. 4.1):
     k:A holds a value in A, mut k:A a location whose getter is () -> A and
     setter A -> (), and ro k:A either. Only allocation makes a location, and
     no expression yields one, so a location is never a value of a variable.
     A location is created at one type, (A, A) in the body's system, so
     mut k:A meets mut k:B only when A and B are equivalent;
   - phantom fields, whose keys start with %: an array's element type, a
     library class's type parameters, a protocol's brand. They exist only in
     types, so a closed row says nothing about them: no value has them as
     keys at run time, and closedness is about the keys a value has;
   - named predicates, possibly recursive, unfolded on demand. A predicate
     denotes a least fixpoint (Defn. 4.6), and values are finite, so a test
     that comes back to a type it is already testing assumes it empty, as
     Frisch, Castagna, and Benzaken's procedure does;
   - type variables, interpreted as any set of values that are not TE rows
     (Castagna and Xu, with that bound): a disjunct with 'a both positive and
     negative is empty, and otherwise its variables drop out, a positive one
     leaving !TE behind. A TypeScript type argument is never a TE row, and
     CoreCheck's Inst checks each one. Unbounded, 'a & TE would not be empty,
     and Let would make every generic function admit TE in its result;
   - polymorphic function types, which are related only to each other, with
     the same number of variables (no instantiation across the binder).

   Every answer of "empty" is sound. Where the test cannot decide, it answers
   "not empty", which only rejects more programs. *)

open Core

type ctx = {
  preds : (string, string list * ty) Hashtbl.t;
  assumed : (ty, unit) Hashtbl.t;  (* types being tested, assumed empty *)
}

let make (p : program) =
  let preds = Hashtbl.create 16 in
  List.iter (function Pred { name; params; ty } -> Hashtbl.replace preds name (params, ty) | _ -> ()) p;
  { preds; assumed = Hashtbl.create 64 }

(* --- type substitution and unfolding -------------------------------------- *)

let rec subst m t =
  if m = [] then t
  else
    match t with
    | TVar a -> ( match List.assoc_opt a m with Some u -> u | None -> t)
    | Top | Bot | Base _ | Lit _ | Token _ -> t
    | Row { kind; fields } -> Row { kind; fields = List.map (fun f -> { f with ty = subst m f.ty }) fields }
    | Arrow (ps, r) -> Arrow (List.map (subst m) ps, subst m r)
    | And (a, b) -> And (subst m a, subst m b)
    | Or (a, b) -> Or (subst m a, subst m b)
    | Not a -> Not (subst m a)
    | Pred (n, args) -> Pred (n, List.map (subst m) args)
    | Forall (vs, b) -> Forall (vs, subst (List.filter (fun (a, _) -> not (List.mem a vs)) m) b)

let unfold ctx name args =
  match Hashtbl.find_opt ctx.preds name with
  | None -> invalid_arg ("undeclared pred " ^ name)
  | Some (params, body) ->
      if List.length params <> List.length args then invalid_arg ("pred " ^ name ^ " given the wrong number of arguments");
      subst (List.combine params args) body

(* A conjunction in one spelling: sorted, without repeats. Tests key their
   assumptions on types, and recursion through a predicate rebuilds the same
   conjunctions, so one spelling for each keeps the set of keys finite. *)
let conj ts =
  match List.sort_uniq compare (List.filter (fun t -> t <> Top) ts) with
  | [] -> Top
  | t :: rest -> List.fold_left (fun acc u -> And (acc, u)) t rest

(* --- primitives and labels --------------------------------------------- *)

type prim = PBase of base | PLit of lit

(* A literal inhabits exactly one base type, so intersecting a base with a
   literal keeps the literal when they agree and is empty otherwise. *)
let inter_prim a b =
  match (a, b) with
  | PBase x, PBase y -> if x = y then Some a else None
  | PBase x, PLit l | PLit l, PBase x -> if base_of_lit l = x then Some (PLit l) else None
  | PLit l, PLit m -> if l = m then Some a else None

(* Is the positive primitive constraint entirely covered by the negatives? *)
let prim_covered p negs =
  match p with
  | PLit l -> List.exists (function PLit m -> m = l | PBase b -> b = base_of_lit l) negs
  | PBase b ->
      List.exists (fun n -> n = PBase b) negs
      (* boolean has exactly two values, so removing both empties it; string
         and number are infinite, so removing literals never does *)
      || (b = Boolean && List.mem (PLit (LBool true)) negs && List.mem (PLit (LBool false)) negs)

(* Two labels conflict when either answers the other: x@0 collides with both
   a bare x and a bare 0. *)
let label_conflict a b = Row.answers a b || Row.answers b a

(* When two labels conflict, the composite is the more informative spelling. *)
let merge_label a b = match (a, b) with Row.Composite _, _ -> a | _, Row.Composite _ -> b | _ -> a

(* --- disjunctive normal form ---------------------------------------------- *)

type atom =
  | APrim of prim
  | ATok of Row.token
  | ARow of Row.kind * field list
  | AArrow of ty list * ty
  | AForall of string list * ty
  | AVar of string

type disjunct = { pos : atom list; neg : atom list }

let top_disjunct = { pos = []; neg = [] }
let product xs ys = List.concat_map (fun a -> List.map (fun b -> { pos = a.pos @ b.pos; neg = a.neg @ b.neg }) ys) xs

let atom_of = function
  | Base b -> APrim (PBase b)
  | Lit l -> APrim (PLit l)
  | Token t -> ATok t
  | Row { kind; fields } -> ARow (kind, fields)
  | Arrow (ps, r) -> AArrow (ps, r)
  | Forall (vs, b) -> AForall (vs, b)
  | TVar a -> AVar a
  | _ -> assert false

(* [seen] holds the predicates being unfolded at the top of this type, so a
   predicate that is its own body without a row between is reported rather
   than unfolded forever (Defn. 4.5(1) rules it out). *)
let rec dnf ctx seen t =
  match t with
  | Top -> [ top_disjunct ]
  | Bot -> []
  | Or (a, b) -> dnf ctx seen a @ dnf ctx seen b
  | And (a, b) -> product (dnf ctx seen a) (dnf ctx seen b)
  | Not a -> dnf_not ctx seen a
  | Forall ([], b) -> dnf ctx seen b
  | Pred (n, args) ->
      if List.mem n seen then invalid_arg ("pred " ^ n ^ " is not contractive");
      dnf ctx (n :: seen) (unfold ctx n args)
  | _ -> [ { pos = [ atom_of t ]; neg = [] } ]

and dnf_not ctx seen t =
  match t with
  | Top -> []
  | Bot -> [ top_disjunct ]
  | Not a -> dnf ctx seen a
  | Or (a, b) -> product (dnf_not ctx seen a) (dnf_not ctx seen b)
  | And (a, b) -> dnf_not ctx seen a @ dnf_not ctx seen b
  | Forall ([], b) -> dnf_not ctx seen b
  | Pred (n, args) ->
      if List.mem n seen then invalid_arg ("pred " ^ n ^ " is not contractive");
      dnf_not ctx (n :: seen) (unfold ctx n args)
  | _ -> [ { pos = []; neg = [ atom_of t ] } ]

(* --- field slots ----------------------------------------------------------

   What a disjunct requires of one field's contents: values of a type (None
   when no value will do), and locations meeting some constraints (None when
   no location will do). A location is one of type A with A equivalent to
   each [eq], below each [le], not equivalent to any [neq], and not below any
   [nle]. *)

type locs = { eq : ty list; le : ty list; neq : ty list; nle : ty list }
type slot = { vals : ty list option; locs : locs option }

let no_locs = { eq = []; le = []; neq = []; nle = [] }
let any_slot = { vals = Some []; locs = Some no_locs }

let slot_of (f : field) =
  match f.mode with
  | Imm -> { vals = Some [ f.ty ]; locs = None }
  | Mut -> { vals = None; locs = Some { no_locs with eq = [ f.ty ] } }
  | Ro -> { vals = Some [ f.ty ]; locs = Some { no_locs with le = [ f.ty ] } }

let slot_and a b =
  {
    vals = (match (a.vals, b.vals) with Some x, Some y -> Some (x @ y) | _ -> None);
    locs =
      (match (a.locs, b.locs) with
      | Some x, Some y -> Some { eq = x.eq @ y.eq; le = x.le @ y.le; neq = x.neq @ y.neq; nle = x.nle @ y.nle }
      | _ -> None);
  }

(* The contents outside field f's constraint. *)
let slot_minus s (f : field) =
  let not_val = Option.map (fun vs -> Not f.ty :: vs) s.vals in
  match f.mode with
  | Imm -> { s with vals = not_val }
  | Mut -> { s with locs = Option.map (fun l -> { l with neq = f.ty :: l.neq }) s.locs }
  | Ro -> { vals = not_val; locs = Option.map (fun l -> { l with nle = f.ty :: l.nle }) s.locs }

(* --- row constraints ----------------------------------------------------- *)

type row_c = { closed : bool; present : (Row.label * slot) list; absent : Row.label list }

let open_c = { closed = false; present = []; absent = [] }
let find_slot l present = List.find_map (fun (l', s) -> if label_conflict l' l then Some s else None) present

let set_slot c l s =
  let matching, rest = List.partition (fun (l', _) -> label_conflict l' l) c.present in
  let label = match matching with (l', _) :: _ -> merge_label l' l | [] -> l in
  { c with present = (label, s) :: rest }

let lacks fields label = not (List.exists (fun (f : field) -> label_conflict f.key label) fields)
let phantom = function Row.Name k -> String.length k > 0 && k.[0] = '%' | _ -> false

let inter_row c (kind, fields) =
  let r_closed = kind = Row.Closed in
  if c.closed && List.exists (fun (f : field) -> (not (phantom f.key)) && find_slot f.key c.present = None) fields then None
  else if r_closed && List.exists (fun (l, _) -> (not (phantom l)) && lacks fields l) c.present then None
  else
    Some
      (List.fold_left
         (fun acc (f : field) ->
           match find_slot f.key acc.present with
           | Some s -> set_slot acc f.key (slot_and s (slot_of f))
           | None -> { acc with present = (f.key, slot_of f) :: acc.present })
         { c with closed = c.closed || r_closed }
         fields)

(* --- the decision procedure ---------------------------------------------- *)

let rec is_empty ctx t =
  if Hashtbl.mem ctx.assumed t then true
  else begin
    Hashtbl.add ctx.assumed t ();
    let r = try List.for_all (disjunct_empty ctx) (dnf ctx [] t) with e -> Hashtbl.remove ctx.assumed t; raise e in
    Hashtbl.remove ctx.assumed t;
    r
  end

(* Reflexivity avoids repeatedly unfolding identical recursive records,
   including their method types, while comparing mutable fields. *)
and sub ctx a b = a = b || is_empty ctx (conj [ a; Not b ])
and equiv ctx a b = sub ctx a b && sub ctx b a

and disjunct_empty ctx d =
  let vars_pos = List.filter_map (function AVar a -> Some a | _ -> None) d.pos in
  let vars_neg = List.filter_map (function AVar a -> Some a | _ -> None) d.neg in
  if List.exists (fun a -> List.mem a vars_neg) vars_pos then true
  else
    let pos = List.filter (function AVar _ -> false | _ -> true) d.pos in
    let neg = List.filter (function AVar _ -> false | _ -> true) d.neg in
    let neg = if vars_pos <> [] then ATok te_token :: neg else neg in
    let prims = List.filter_map (function APrim p -> Some p | _ -> None) in
    let is_row = function ATok _ | ARow _ -> true | _ -> false in
    let is_fun = function AArrow _ | AForall _ -> true | _ -> false in
    let kinds =
      List.length
        (List.filter Fun.id [ prims pos <> []; List.exists is_row pos; List.exists is_fun pos ])
    in
    if kinds > 1 then true  (* a value is one of a primitive, a row, or a function *)
    else if prims pos <> [] then prims_empty (prims pos) (prims neg)
    else if List.exists is_row pos then rows_empty ctx pos neg
    else if List.exists is_fun pos then funs_empty ctx pos neg
    else
      (* Unconstrained: every value but the negatives. Each kind must be
         covered; no negative covers every function, so functions remain. *)
      false

and prims_empty pos neg =
  match
    List.fold_left (fun acc p -> Option.bind acc (fun a -> inter_prim a p)) (Some (List.hd pos)) (List.tl pos)
  with
  | None -> true
  | Some p -> prim_covered p neg

and rows_empty ctx pos neg =
  let toks = List.sort_uniq compare (List.filter_map (function ATok t -> Some t | _ -> None) pos) in
  let neg_toks = List.filter_map (function ATok t -> Some t | _ -> None) neg in
  match toks with
  | _ :: _ :: _ -> true  (* two tokens: disjoint *)
  | [ t ] when List.mem t neg_toks -> true
  | _ -> (
      (* With no token required, the tag can be one no negative names. *)
      let bare = match toks with [ t ] -> t = Row.Tok "Null" || t = Row.Tok "Undefined" | _ -> false in
      let rows = List.filter_map (function ARow (k, fs) -> Some (k, fs) | _ -> None) pos in
      let rows = if bare then (Row.Closed, []) :: rows else rows in
      match List.fold_left (fun acc r -> Option.bind acc (fun c -> inter_row c r)) (Some open_c) rows with
      | None -> true
      | Some c -> row_diff_empty ctx c (List.filter_map (function ARow (k, fs) -> Some (k, fs) | _ -> None) neg))

and slot_empty ctx s =
  (match s.vals with None -> true | Some vs -> is_empty ctx (conj vs))
  && match s.locs with None -> true | Some l -> locs_empty ctx l

(* A location always holds a value of its type, as it is created with one, so
   no location has an empty type. *)
and locs_empty ctx l =
  match l.eq with
  | a :: others ->
      is_empty ctx a
      || List.exists (fun b -> not (equiv ctx a b)) others
      || List.exists (fun b -> not (sub ctx a b)) l.le
      || List.exists (fun b -> equiv ctx a b) l.neq
      || List.exists (fun b -> sub ctx a b) l.nle
  | [] ->
      (* Any type below every [le] will do; the largest is their meet. *)
      let m = conj l.le in
      is_empty ctx m || List.exists (fun b -> sub ctx m b) l.nle

and row_c_empty ctx c =
  List.exists (fun (_, s) -> slot_empty ctx s) c.present
  || List.exists (fun a -> List.exists (fun (l, _) -> label_conflict l a) c.present) c.absent

(* c minus the negative rows: a value is outside a row type n
   when some field of n is missing from it, or its contents are outside n's
   constraint there. *)
and row_diff_empty ctx c negs =
  if row_c_empty ctx c then true
  else
    match negs with
    | [] -> false
    | (kind, fields) :: rest ->
        let n_closed = kind = Row.Closed in
        let present_labels = List.map fst c.present in
        let c_lacks l = not (List.exists (fun l' -> label_conflict l' l) present_labels) in
        let covers_nothing =
          (n_closed && not c.closed)
          || (c.closed && List.exists (fun (f : field) -> (not (phantom f.key)) && c_lacks f.key) fields)
          || (c.closed && n_closed && List.exists (fun l -> (not (phantom l)) && lacks fields l) present_labels)
        in
        if covers_nothing then row_diff_empty ctx c rest
        else
          List.for_all
            (fun (f : field) ->
              let absent = { c with absent = f.key :: c.absent } in
              let s = match find_slot f.key c.present with Some s -> s | None -> any_slot in
              let refined = set_slot c f.key (slot_minus s f) in
              row_diff_empty ctx absent rest && row_diff_empty ctx refined rest)
            fields

(* Function types are never empty: a function that never returns has every
   result type. An intersection of them is covered when one of them is below
   a negative. *)
and funs_empty ctx pos neg =
  (* A shorter overload says nothing about the result at a longer
     arity. Keep JS prefix subtyping for ordinary single arrows only. *)
  let overloaded = List.length (List.filter (function AArrow _ -> true | _ -> false) pos) > 1 in
  let covers p n =
    match p, n with
    | AArrow (xs, _), AArrow (ys, _) when overloaded && List.length xs <> List.length ys -> false
    | _ -> fun_sub ctx p n
  in
  List.exists (fun p -> List.exists (covers p) neg) pos

(* A function taking fewer parameters can be called with more arguments:
   JavaScript drops the extras. *)
and fun_sub ctx p n =
  match (p, n) with
  | AArrow (p1, r1), AArrow (p2, r2) ->
      List.length p1 <= List.length p2
      && List.for_all2 (fun a b -> sub ctx b a) p1 (List.filteri (fun i _ -> i < List.length p1) p2)
      && sub ctx r1 r2
  | AForall (v1, b1), AForall (v2, b2) ->
      List.length v1 = List.length v2 && sub ctx b1 (subst (List.combine v2 (List.map (fun v -> TVar v) v1)) b2)
  | _ -> false

let is_inhabited ctx t = not (is_empty ctx t)
