(* The core checker (goal 2): CoreSub's emptiness test and subtyping over the
   core's types, and CoreCheck's typing rules. Each test names the rule or
   definition of main_named it pins. *)

open Ts_hoare_logic
open Core

let failures = ref 0
let total = ref 0

let check name cond =
  incr total;
  if not cond then (
    incr failures;
    Printf.printf "FAIL  %s\n" name)

(* --- types ----------------------------------------------------------------- *)

let str = Base String
let float = Base Number
let lit s = Lit (LStr s)
let num n = Lit (LNum n)
let tok c = Token (Row.Tok c)
let anon = Token Row.Anon
let te = Token te_token
let field ?(mode = Imm) k ty = { key = Row.Name k; mode; ty }
let row ?(closed = false) fs = Row { kind = (if closed then Row.Closed else Row.Open); fields = fs }
let pos i ty = { key = Row.Pos i; mode = Imm; ty }

let preds =
  [
    (* pred IntList = Nil | Cons(Float, IntList) *)
    Pred { name = "List"; params = []; ty = Or (tok "Nil", And (tok "Cons", row ~closed:true [ pos 0 float; pos 1 (Pred ("List", [])) ])) };
    (* A class, as main_named App. C.4 writes one: a branded row. *)
    Pred { name = "Dog"; params = []; ty = And (anon, row [ field "is%Dog" (tok "Dog"); field ~mode:Mut "breed" str ]) };
    Pred { name = "Box"; params = [ "a" ]; ty = row [ field ~mode:Mut "v" (TVar "a") ] };
  ]

let ctx = CoreSub.make preds
let sub a b = CoreSub.sub ctx a b
let empty t = CoreSub.is_empty ctx t

(* --- emptiness and subtyping (Defn. 4.1, 4.2) ------------------------------- *)

let () =
  check "a literal is below its base type" (sub (lit "a") str);
  check "two tokens are disjoint" (empty (And (tok "A", tok "B")));
  check "a token row is not every row" (not (sub (row []) (tok "A")));
  check "width: more fields is a subtype" (sub (row [ field "a" float; field "b" str ]) (row [ field "a" float ]));
  check "a closed row is below the open one" (sub (row ~closed:true [ field "a" float ]) (row [ field "a" float ]));
  check "an open row is not below the closed one" (not (sub (row [ field "a" float ]) (row ~closed:true [ field "a" float ])));
  check "an immutable field is covariant" (sub (row [ field "a" (lit "x") ]) (row [ field "a" str ]));
  check "a mut field is invariant" (not (sub (row [ field ~mode:Mut "a" (lit "x") ]) (row [ field ~mode:Mut "a" str ])));
  check "a mut field equals itself" (sub (row [ field ~mode:Mut "a" str ]) (row [ field ~mode:Mut "a" str ]));
  check "a mut field is below its read-only view" (sub (row [ field ~mode:Mut "a" (lit "x") ]) (row [ field ~mode:Ro "a" str ]));
  check "an immutable field is below the read-only view" (sub (row [ field "a" (lit "x") ]) (row [ field ~mode:Ro "a" str ]));
  check "a mut field is not an immutable one" (not (sub (row [ field ~mode:Mut "a" str ]) (row [ field "a" str ])));
  check "the read-only view is not a mut field" (not (sub (row [ field ~mode:Ro "a" str ]) (row [ field ~mode:Mut "a" str ])));
  (* Rule 5.1: a test of a mut field's contents splits nothing. *)
  check "a pattern on a mut field's contents leaves the mut type whole"
    (not (empty (And (row [ field ~mode:Mut "a" (Or (str, float)) ], Not (row [ field ~mode:Ro "a" str ])))));
  check "null has no fields (D2)" (empty (And (null_ty, row [ field "a" Top ])));
  check "null is a bare row" (sub null_ty (row []));
  check "a function type is never empty" (not (empty (Arrow ([ str ], Bot))));
  check "arrows: contravariant parameters" (sub (Arrow ([ str ], float)) (Arrow ([ lit "x" ], float)));
  check "arrows: covariant results" (sub (Arrow ([ str ], num 1.)) (Arrow ([ str ], float)));
  check "an arrow with fewer parameters takes more arguments" (sub (Arrow ([], float)) (Arrow ([ str ], float)));
  check "a tuple is a closed row tagged \"\" (Prop. 4.4(4))"
    (sub (And (anon, row ~closed:true [ pos 0 str ])) (And (anon, row [ pos 0 str ])));
  check "a row tagged \"\" is no TE row" (empty (And (And (anon, row []), te)))

(* --- predicates (Defn. 4.5, 4.6) -------------------------------------------- *)

let () =
  let list : ty = Pred ("List", []) in
  check "Nil is a List" (sub (tok "Nil") list);
  check "a Cons of a Nil is a List" (sub (And (tok "Cons", row ~closed:true [ pos 0 float; pos 1 (tok "Nil") ])) list);
  check "a List is Nil or a Cons" (sub list (Or (tok "Nil", tok "Cons")));
  check "a List is not always Nil" (not (sub list (tok "Nil")));
  check "a List equals its unfolding" (sub list (Or (tok "Nil", And (tok "Cons", row ~closed:true [ pos 0 float; pos 1 list ]))));
  check "a parametric pred instantiates" (sub (Pred ("Box", [ str ])) (row [ field ~mode:Mut "v" str ]));
  check "a parametric pred is invariant through a mut field" (not (sub (Pred ("Box", [ lit "x" ])) (Pred ("Box", [ str ]))))

(* --- type variables ------------------------------------------------------- *)

let () =
  let a = TVar "a" in
  check "'a is below itself" (sub a a);
  check "'a is below Top" (sub a Top);
  check "'a is not below another type" (not (sub a str));
  check "nothing but Bot is below 'a" (not (sub str a) && sub Bot a);
  check "'a is no TE row" (empty (And (a, te)));
  check "forall is congruent" (sub (Forall ([ "a" ], Arrow ([ a ], a))) (Forall ([ "b" ], Arrow ([ TVar "b" ], Top))));
  check "no instantiation across forall" (not (sub (Forall ([ "a" ], Arrow ([ a ], a))) (Arrow ([ Top ], Top))))

(* --- typing rules (Fig. 4, App. D.4) -------------------------------------- *)

let fn ?(tparams = []) params ret body = Fun { name = "f"; src = { file = "t.ts"; line = 1 }; lam = { tparams; params; ret; body; rest = false } }
let result decls = match List.rev (CoreCheck.program (preds @ decls)) with r :: _ -> r.CoreCheck.error | [] -> Some "no function"
let ok decls = result decls = None
(* VERBOSE=1 prints why each refused program was refused. *)
let refused decls =
  let r = result decls in
  (match (r, Sys.getenv_opt "VERBOSE") with Some msg, Some _ -> print_endline ("  refused: " ^ msg) | _ -> ());
  r <> None
let v x = Var x
let new_row inits = New (Row.Anon, List.map (fun (k, mode, ty, value) -> { ikey = Row.Name k; imode = mode; ity = ty; ivalue = value }) inits)

let () =
  let cell = And (anon, row [ field ~mode:Mut "v" (Or (str, float)) ]) in
  check "Read synthesizes the field's type" (ok [ fn [ ("c", cell) ] (Or (str, float)) (Read (v "c", Row.Name "v")) ]);
  check "Read of a missing field is refused" (refused [ fn [ ("c", cell) ] Top (Read (v "c", Row.Name "w")) ]);
  check "Write checks against the mut type" (ok [ fn [ ("c", cell) ] Top (Write (v "c", Row.Name "v", Num 1.)) ]);
  check "Write of the wrong type is refused" (refused [ fn [ ("c", cell) ] Top (Write (v "c", Row.Name "v", Bool true)) ]);
  check "Write to a read-only view is refused"
    (refused [ fn [ ("c", row [ field ~mode:Ro "v" str ]) ] Top (Write (v "c", Row.Name "v", Str "s")) ]);
  check "Write to a union whose cases disagree is refused"
    (refused [ fn [ ("c", Or (row [ field ~mode:Mut "v" str ], row [ field ~mode:Mut "v" float ])) ] Top (Write (v "c", Row.Name "v", Str "s")) ]);
  check "Row synthesizes a closed row tagged \"\""
    (ok [ fn [] (And (anon, row ~closed:true [ field "a" float ])) (new_row [ ("a", Imm, float, Num 1.) ]) ]);
  check "Row checks each value" (refused [ fn [] Top (new_row [ ("a", Imm, float, Str "s") ]) ]);
  (* Match: exhaustiveness, Remark 4.3(2), and narrowing of the scrutinee,
     Remark 4.3(4). *)
  let x = Or (str, float) in
  check "a match covering the scrutinee is accepted"
    (ok [ fn [ ("x", x) ] str (Match (v "x", [ (PType str, Val (v "x")); (PType float, Val (Str "n")) ])) ]);
  check "a match that misses a case is refused" (refused [ fn [ ("x", x) ] str (Match (v "x", [ (PType str, Val (v "x")) ])) ]);
  check "a match narrows the scrutinee in each arm"
    (ok [ fn [ ("x", x) ] float (Match (v "x", [ (PType str, Val (Num 0.)); (PWild, Val (v "x")) ])) ]);
  check "a match splitting a mut field's contents is refused (Rule 5.1)"
    (refused
       [ fn [ ("c", cell) ] Top
           (Match (v "c", [ (PFields (None, [ (Row.Name "v", PType str) ]), Val Undefined); (PFields (None, [ (Row.Name "v", PType float) ]), Val Undefined) ])) ]);
  (* Rule 5.1: a test splits only an immutable field's contents. *)
  let kind ty = row [ field ~mode:Ro "kind" ty ] in
  check "a test of a mut field's contents is refused"
    (refused [ fn [ ("s", row [ field ~mode:Mut "kind" str ]) ] Top (Cast (kind (lit "circle"), v "s")) ]);
  check "a test of a field the type does not mention is refused"
    (refused [ fn [ ("s", Not te) ] Top (Cast (kind (lit "circle"), v "s")) ]);
  check "a test of an immutable field's contents is accepted"
    (ok [ fn [ ("s", row [ field "kind" str ]) ] Top (Cast (kind (lit "circle"), v "s")) ]);
  check "a presence test passes every value, so it is accepted on a mut field"
    (ok [ fn [ ("s", row [ field ~mode:Mut "kind" str ]) ] Top (Cast (kind (Not te), v "s")) ]);
  check "a pattern on a mut field's contents is refused"
    (refused
       [ fn [ ("s", row [ field ~mode:Mut "kind" str ]) ] Top (Match (v "s", [ (PFields (None, [ (Row.Name "kind", PType (lit "circle")) ]), Val Undefined); (PWild, Val Undefined) ])) ]);
  (* A union whose mut tags are disjoint: each member's tag location holds
     one literal only, so a test of the tag decides the member. *)
  let member tag rest = And (anon, row ([ field ~mode:Mut "kind" (lit tag) ] @ rest)) in
  let shape = Or (member "circle" [ field ~mode:Mut "r" float ], member "square" [ field ~mode:Mut "side" float ]) in
  check "a test of a mut tag that each member decides narrows the object"
    (ok
       [ fn [ ("s", shape) ] float
           (Match (v "s", [ (PFields (None, [ (Row.Name "kind", PType (lit "circle")) ]), Read (v "s", Row.Name "r")); (PWild, Read (v "s", Row.Name "side")) ])) ]);
  check "a member of the union cannot be passed where its tag may be rewritten"
    (refused
       [ fn [ ("s", shape); ("retag", Arrow ([ And (anon, row [ field ~mode:Mut "kind" (Or (lit "circle", lit "square")) ]) ], Top)) ] Top
           (App (v "retag", [ v "s" ])) ]);
  let view tag rest = And (anon, row ([ field ~mode:Ro "tag" (lit tag) ] @ rest)) in
  check "a read-only view of a tag that each member decides narrows the object"
    (ok
       [ fn [ ("p", Or (view "dog" [ field ~mode:Mut "bark" str ], view "cat" [ field ~mode:Mut "meow" str ])) ] str
           (Match (v "p", [ (PFields (None, [ (Row.Name "tag", PType (lit "dog")) ]), Read (v "p", Row.Name "bark")); (PWild, Read (v "p", Row.Name "meow")) ])) ]);
  check "a location of empty type does not exist"
    (empty (And (row [ field ~mode:Ro "tag" (lit "cat") ], row [ field ~mode:Ro "tag" (lit "dog") ])));
  check "a cast naming an immutable field that is not a brand is refused"
    (refused [ fn [ ("s", row [ field "kind" str ]) ] Top (Cast (row [ field "kind" (lit "circle") ], v "s")) ]);
  check "a brand built mutable is refused"
    (refused [ fn [] Top (Let ("t", New (Row.Tok "Dog", []), new_row [ ("is%Dog", Mut, tok "Dog", v "t"); ("breed", Mut, str, Str "lab") ])) ]);
  (* Tuples are arrays (tok(Array)); phantom fields are no keys. *)
  let tuple = And (tok "Array", row ~closed:true [ pos 0 float; pos 1 float ]) in
  let array_like = And (tok "Array", row [ field ~mode:Mut "%elem" float ]) in
  check "a tuple and an array of the same length are not disjoint" (not (empty (And (tuple, array_like))));
  check "a cast may not read a phantom field"
    (refused [ fn [ ("x", array_like) ] Top (Cast (row [ field ~mode:Ro "%elem" float ], v "x")) ]);
  (* Cast: discriminant types only (Corollary 6.5). *)
  check "a cast narrows" (ok [ fn [ ("x", x) ] str (Cast (str, v "x")) ]);
  check "a cast to a mut field's type is refused" (refused [ fn [ ("x", Top) ] Top (Cast (row [ field ~mode:Mut "v" str ], v "x")) ]);
  check "a cast to a function type is refused" (refused [ fn [ ("x", Top) ] Top (Cast (Arrow ([], Top), v "x")) ]);
  (* Brands: the test of a class's brand narrows to the class (App. C.4). *)
  let brand = row [ field "is%Dog" (tok "Dog") ] in
  check "a brand test narrows to the class"
    (ok [ fn [ ("x", And (anon, row [])) ] str (Let ("d", Cast (brand, v "x"), Read (v "d", Row.Name "breed"))) ]);
  check "a row with a brand must be in its class"
    (refused [ fn [] Top (Let ("t", New (Row.Tok "Dog", []), new_row [ ("is%Dog", Imm, tok "Dog", v "t") ])) ]);
  check "a row with a brand and its class's fields is accepted"
    (ok [ fn [] Top (Let ("t", New (Row.Tok "Dog", []), new_row [ ("is%Dog", Imm, tok "Dog", v "t"); ("breed", Mut, str, Str "lab") ])) ]);
  (* NewWith: a row on the object a library constructor builds, as a class
     extending Map builds its instances. *)
  let map = And (anon, row [ field "is%Map" (tok "Map") ]) in
  let counter = Pred { name = "Counter"; params = []; ty = And (And (anon, row [ field "is%Counter" (tok "Counter"); field ~mode:Mut "hits" float ]), map) } in
  let ctor ?(host = Some (Construct "Map")) params = Prim { name = "Map.new"; tparams = []; params; rest = None; ret = map; host } in
  let build ?(brand = Imm) ?(hits = true) ?(extra = []) args =
    let inits =
      ({ ikey = Row.Name "is%Counter"; imode = brand; ity = tok "Counter"; ivalue = v "t" }
      :: (if hits then [ { ikey = Row.Name "hits"; imode = Mut; ity = float; ivalue = Num 0. } ] else []))
      @ extra
    in
    fn [] (Pred ("Counter", [])) (Let ("t", New (Row.Tok "Counter", []), Let ("m", New (Row.Tok "Map", []), NewWith ("Map.new", [], args, inits))))
  in
  check "a class's fields on a library constructor's object make an instance of the class" (ok [ counter; ctor [ str ]; build [ Str "x" ] ]);
  check "a brand added mutable is refused" (refused [ counter; ctor [ str ]; build ~brand:Mut [ Str "x" ] ]);
  check "a row with a brand must be in its class, on a library object too" (refused [ counter; ctor [ str ]; build ~hits:false [ Str "x" ] ]);
  check "the library constructor's arguments are checked" (refused [ counter; ctor [ str ]; build [ Num 1. ] ]);
  check "only a library constructor's object may be extended" (refused [ counter; ctor ~host:(Some (Method "m")) [ str ]; build [ Str "x" ] ]);
  check "a field the library object's type already has is not added"
    (refused [ counter; ctor [ str ]; build ~extra:[ { ikey = Row.Name "is%Map"; imode = Imm; ity = tok "Map"; ivalue = v "m" } ] [ Str "x" ] ]);
  (* Let, Raise-TE, Raise-UE, Leto (App. C.5). *)
  let te_float = And (te, row ~closed:true [ pos 0 float ]) in
  check "Let passes a tracked exception on, so the result must admit it"
    (refused [ fn [] str (Let ("y", RaiseTE (Num 1.), Val (Str "s"))) ]);
  check "a result that admits the tracked exception is accepted"
    (ok [ fn [] (Or (str, te_float)) (Let ("y", RaiseTE (Num 1.), Val (Str "s"))) ]);
  check "an untracked raise is Bot" (ok [ fn [] str (Raise (Str "boom")) ]);
  check "leto binds the outcome or the caught UE row"
    (ok
       [ fn [] (Or (str, Not te)) (Leto ("o", Raise (Str "boom"), Match (v "o", [ (PFields (Some ue_token, [ (Row.Pos 0, PVar "z") ]), Val (v "z")); (PWild, Val (Str "ok")) ]))) ]);
  (* Inst. *)
  let id = Fun { name = "id"; src = { file = "t.ts"; line = 1 }; lam = { tparams = [ "a" ]; params = [ ("x", TVar "a") ]; ret = TVar "a"; body = Val (v "x"); rest = false } } in
  check "a generic function checks" (ok [ id ]);
  let poly = Forall ([ "a" ], Arrow ([ TVar "a" ], TVar "a")) in
  let optional = Or (poly, undefined_ty) in
  let instantiate t args = fn [ ("p", t) ] float (Let ("g", TApp (v "p", args), App (v "g", [ Num 1. ]))) in
  let defined t = And (t, Not undefined_ty) in
  check "defined generic cell" (ok [ instantiate (defined optional) [ float ] ]);
  check "defined generic cell with reversed union" (ok [ instantiate (defined (Or (undefined_ty, poly))) [ float ] ]);
  check "optional generic cell is unsafe" (refused [ instantiate optional [ float ] ]);
  check "another exclusion does not rule out undefined" (refused [ instantiate (And (optional, Not str)) [ float ] ]);
  check "defined cell still requires matching arity" (refused [ instantiate (defined optional) [] ]);
  check "defined cell still rejects TE" (refused [ instantiate (defined optional) [ Top ] ]);
  check "unbound type variables are translation errors"
    (match CoreCheck.program [ fn [] (TVar "free") (Val Undefined) ] with
    | exception CoreCheck.Ill_formed (_ :: _) -> true
    | _ -> false);
  check "an instantiation applies" (ok [ id; fn [] float (Let ("g", TApp (v "id", [ float ]), App (v "g", [ Num 1. ]))) ]);
  check "an argument of the wrong type is refused" (refused [ id; fn [] float (Let ("g", TApp (v "id", [ float ]), App (v "g", [ Str "s" ]))) ]);
  check "a type argument that admits TE is refused" (refused [ id; fn [] Top (Let ("g", TApp (v "id", [ Top ]), Val Undefined)) ]);
  check "a generic function cannot use 'a as a string" (refused [ fn ~tparams:[ "a" ] [ ("x", TVar "a") ] str (Val (v "x")) ])

let () =
  let unary = Arrow ([ float ], str) and binary = Arrow ([ float; str ], float) in
  let call t args r = fn [ ("op", t) ] r (App (v "op", args)) in
  let one = [ Num 0. ] and two = [ Num 0.; Str "s" ] in
  check "overload exact arity" (ok [ call (And (unary, binary)) two float ]);
  check "overload reversed order" (ok [ call (And (binary, unary)) one str ]);
  check "overload checks argument" (refused [ call (And (unary, binary)) [ Num 0.; Num 1. ] float ]);
  check "overload checks result" (refused [ call (And (unary, binary)) two str ]);
  check "overload subtype cannot use a shorter branch" (not (sub (And (unary, binary)) (Arrow ([float; str], str))));
  check "overload must exist on every union arm" (refused [ call (Or (And (unary, binary), unary)) two float ]);
  check "ambiguous arity is refused" (refused [ call (And (unary, Arrow ([ float ], float))) one str ]);
  let a = TVar "a" and b = TVar "b" and x = TVar "x" in
  let diag = Forall ([ "a"; "b" ], Arrow ([ a; b ], a)) in
  let target = Forall ([ "x" ], Arrow ([ x; x ], x)) in
  let adapt src ts = fn [ ("op", src) ] target (Poly (v "op", "x", ts)) in
  check "diagonal instantiation" (ok [ adapt diag [ x; x ] ]);
  check "diagonal arity" (refused [ adapt diag [ x ] ]);
  check "diagonal cannot instantiate with TE" (refused [ adapt diag [ x; Top ] ]);
  check "vacuous abstraction preserves result" (refused [ adapt (Arrow ([ Top; Top ], float)) [] ]);
  check "no reference generalisation" (refused [ fn [ ("r", row [field ~mode:Mut "v" str]) ] Top (Poly (v "r", "x", [])) ]);
  check "no capture of enclosing binder"
    (match CoreCheck.program [ fn ~tparams:["x"] [ ("op", Arrow ([], x)) ] Top (Poly (v "op", "x", [])) ] with
     | exception CoreCheck.Ill_formed (_ :: _) -> true | _ -> false);
  check "registered keys do not alias strings" (not (Row.answers (Row.Registered "k") (Row.Name "k")));
  check "registered keys cannot repeat" (not (Row.well_keyed [Row.Registered "k"; Row.Registered "k"]))

let () =
  Printf.printf "core checker: %d/%d passed\n" (!total - !failures) !total;
  if !failures > 0 then exit 1
