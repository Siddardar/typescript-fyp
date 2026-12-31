open Ts_hoare_logic

let failures = ref 0
let total = ref 0

let check name cond =
  incr total;
  if not cond then (
    incr failures;
    Printf.printf "FAIL  %s\n" name)

let read s = CoreJson.of_string s
let malformed s = match read s with exception CoreJson.Malformed _ -> true | _ -> false
let errors s = CoreWf.check (read s)

(* A small program in the front end's JSON: one pred, one prim, one function
   that matches on a snapshot and casts after a call. *)
let program =
  {|{"decls":[
  {"d":"pred","name":"Cell","ty":{"t":"row","open":true,"fields":[
    {"key":{"name":"v"},"mode":"mut","ty":{"t":"or","args":[{"t":"base","b":"Str"},{"t":"base","b":"Float"}]}}]}},
  {"d":"prim","name":"str.toUpperCase","params":[{"t":"base","b":"Str"}],"ret":{"t":"base","b":"Str"}},
  {"d":"fun","name":"f","src":{"file":"a.ts","line":3},"lam":{"v":"lam",
    "params":[{"x":"c","ty":{"t":"pred","name":"Cell"}}],"ret":{"t":"token","tok":"Undefined"},
    "body":{"e":"let","x":"%t1","rhs":{"e":"read","v":{"v":"var","x":"c"},"key":{"name":"v"}},
      "body":{"e":"match","v":{"v":"var","x":"%t1"},"arms":[
        {"p":{"p":"type","ty":{"t":"base","b":"Str"}},
         "body":{"e":"let","x":"%t2","rhs":{"e":"cast","ty":{"t":"base","b":"Str"},"v":{"v":"var","x":"%t1"}},
           "body":{"e":"app","f":{"v":"var","x":"str.toUpperCase"},"args":[{"v":"var","x":"%t2"}]}}},
        {"p":{"p":"wild"},"body":{"e":"val","v":{"v":"undefined"}}}]}}}}
]}|}

(* --- reading ---------------------------------------------------------------- *)

let () =
  let p = read program in
  check "reads three declarations" (List.length p = 3);
  check "the pred comes first" (match p with Core.Pred { name = "Cell"; _ } :: _ -> true | _ -> false);
  check "the prim has no rest parameter"
    (List.exists (function Core.Prim { rest = None; _ } -> true | _ -> false) p);
  check "a composite key reads as Composite"
    (CoreJson.key (Yojson.Safe.from_string {|{"name":"x","pos":1}|}) = Row.Composite ("x", 1));
  check "an empty token is the anonymous one" (CoreJson.token (`String "") = Row.Anon);
  check "an and of nothing is Top" (CoreJson.ty (Yojson.Safe.from_string {|{"t":"and","args":[]}|}) = Core.Top);
  check "an or folds left"
    (CoreJson.ty (Yojson.Safe.from_string {|{"t":"or","args":[{"t":"top"},{"t":"bot"},{"t":"top"}]}|})
    = Core.Or (Core.Or (Core.Top, Core.Bot), Core.Top))

let () =
  check "an unknown expression form is malformed" (malformed {|{"decls":[{"d":"fun","name":"f","src":{"file":"a","line":1},"lam":{"v":"lam","params":[],"ret":{"t":"top"},"body":{"e":"loop"}}}]}|});
  check "a missing field is malformed" (malformed {|{"decls":[{"d":"pred","name":"P"}]}|});
  check "a key with neither name nor position is malformed"
    (malformed {|{"decls":[{"d":"pred","name":"P","ty":{"t":"row","open":true,"fields":[{"key":{},"mode":"mut","ty":{"t":"top"}}]}}]}|});
  check "an unknown mode is malformed"
    (malformed {|{"decls":[{"d":"pred","name":"P","ty":{"t":"row","open":true,"fields":[{"key":{"name":"f"},"mode":"weak","ty":{"t":"top"}}]}}]}|});
  check "a fun must hold a lambda"
    (malformed {|{"decls":[{"d":"fun","name":"f","src":{"file":"a","line":1},"lam":{"v":"num","n":1}}]}|})

(* --- printing ----------------------------------------------------------------- *)

let contains s sub =
  let n = String.length sub in
  let rec go i = i + n <= String.length s && (String.sub s i n = sub || go (i + 1)) in
  go 0

let () =
  let out = CorePrint.show_program (read program) in
  check "prints the pred" (contains out "pred Cell = {mut v: Str | Float}");
  check "prints the prim" (contains out "prim str.toUpperCase : (Str) -> Str");
  check "prints the cast" (contains out "let %t2 = <Str> %t1 in");
  check "prints the match arm" (contains out "| Str ->");
  check "prints the source line" (contains out "-- a.ts:3");
  check "prints null as null" (CorePrint.show_ty Core.null_ty = "null");
  check "prints a closed row with _c"
    (CorePrint.show_ty (Core.Row { kind = Row.Closed; fields = [] }) = "{}_c");
  check "brackets an arrow inside a union"
    (CorePrint.show_ty (Core.Or (Core.Arrow ([], Core.Top), Core.Bot)) = "(() -> Top) | Bot")

(* --- well-formedness ------------------------------------------------------------- *)

let fn body = Printf.sprintf {|{"decls":[{"d":"fun","name":"f","src":{"file":"a","line":1},"lam":{"v":"lam","params":[{"x":"p","ty":{"t":"top"}}],"ret":{"t":"top"},"body":%s}}]}|} body

let () =
  check "the sample program is well formed" (errors program = []);
  check "an unbound variable is reported" (errors (fn {|{"e":"val","v":{"v":"var","x":"q"}}|}) <> []);
  check "a parameter is bound" (errors (fn {|{"e":"val","v":{"v":"var","x":"p"}}|}) = []);
  check "a let binds in its body only"
    (errors (fn {|{"e":"let","x":"a","rhs":{"e":"val","v":{"v":"var","x":"a"}},"body":{"e":"val","v":{"v":"var","x":"a"}}}|}) <> []);
  check "a let rec binds in its own body"
    (errors (fn {|{"e":"letrec","binds":[{"x":"g","ty":{"t":"top"},"lam":{"v":"lam","params":[],"ret":{"t":"top"},"body":{"e":"app","f":{"v":"var","x":"g"},"args":[]}}}],"body":{"e":"app","f":{"v":"var","x":"g"},"args":[]}}|}) = []);
  check "a pattern binds in its arm"
    (errors (fn {|{"e":"match","v":{"v":"var","x":"p"},"arms":[{"p":{"p":"typed","x":"s","ty":{"t":"base","b":"Str"}},"body":{"e":"val","v":{"v":"var","x":"s"}}}]}|}) = []);
  check "a pattern's binder does not leak to the next arm"
    (errors (fn {|{"e":"match","v":{"v":"var","x":"p"},"arms":[{"p":{"p":"var","x":"s"},"body":{"e":"val","v":{"v":"null"}}},{"p":{"p":"wild"},"body":{"e":"val","v":{"v":"var","x":"s"}}}]}|}) <> []);
  check "an undeclared pred is reported"
    (errors {|{"decls":[{"d":"prim","name":"g","params":[{"t":"pred","name":"Nope"}],"ret":{"t":"top"}}]}|} <> []);
  check "a row with a repeated name is reported"
    (errors (fn {|{"e":"new","tok":"","fields":[{"key":{"name":"x"},"mode":"mut","ty":{"t":"top"},"v":{"v":"num","n":1}},{"key":{"name":"x"},"mode":"mut","ty":{"t":"top"},"v":{"v":"num","n":2}}]}|}) <> []);
  check "a composite key clashes with its own name"
    (errors (fn {|{"e":"new","tok":"","fields":[{"key":{"name":"x","pos":0},"mode":"imm","ty":{"t":"top"},"v":{"v":"num","n":1}},{"key":{"name":"x"},"mode":"imm","ty":{"t":"top"},"v":{"v":"num","n":2}}]}|}) <> []);
  check "two declarations with one name are reported"
    (errors {|{"decls":[{"d":"pred","name":"P","ty":{"t":"top"}},{"d":"pred","name":"P","ty":{"t":"bot"}}]}|} <> []);
  check "a skipped function's name is in scope for callers"
    (errors {|{"decls":[{"d":"skipped","name":"g","reason":"array","src":{"file":"a","line":1}},
      {"d":"fun","name":"f","src":{"file":"a","line":2},"lam":{"v":"lam","params":[],"ret":{"t":"top"},"body":{"e":"app","f":{"v":"var","x":"g"},"args":[]}}}]}|} = [])

(* --- generics, exceptions, globals ------------------------------------------- *)

let () =
  let p =
    read
      {|{"decls":[
    {"d":"pred","name":"Array","params":["a"],"ty":{"t":"and","args":[{"t":"token","tok":"Array"},
      {"t":"row","open":true,"fields":[{"key":{"name":"%elem"},"mode":"mut","ty":{"t":"tvar","name":"a"}}]}]}},
    {"d":"prim","name":"array.get","tparams":["a"],"params":[{"t":"pred","name":"Array","args":[{"t":"tvar","name":"a"}]},{"t":"base","b":"Float"}],
      "ret":{"t":"or","args":[{"t":"tvar","name":"a"},{"t":"token","tok":"Undefined"}]}},
    {"d":"global","name":"count","ty":{"t":"base","b":"Float"},"src":{"file":"a.ts","line":1}},
    {"d":"fun","name":"id","src":{"file":"a.ts","line":2},"lam":{"v":"lam","tparams":["T"],
      "params":[{"x":"x","ty":{"t":"tvar","name":"T"}}],"ret":{"t":"tvar","name":"T"},"body":{"e":"val","v":{"v":"var","x":"x"}}}},
    {"d":"fun","name":"g","src":{"file":"a.ts","line":3},"lam":{"v":"lam","params":[],"ret":{"t":"base","b":"Float"},
      "body":{"e":"leto","x":"o","rhs":{"e":"raise","v":{"v":"num","n":1}},
        "body":{"e":"let","x":"f","rhs":{"e":"tapp","v":{"v":"var","x":"id"},"tys":[{"t":"base","b":"Float"}]},
          "body":{"e":"app","f":{"v":"var","x":"f"},"args":[{"v":"num","n":2}]}}}}}
  ]}|}
  in
  check "generic program is well formed" (CoreWf.check p = []);
  let out = CorePrint.show_program p in
  check "prints a parameterised pred" (contains out "pred Array['a] = tok(Array) & {mut %elem: 'a}");
  check "prints a polymorphic prim" (contains out "prim array.get : forall 'a. (Array['a], Float) -> ('a | undefined)");
  check "prints a global" (contains out "global count : {mut contents: Float}");
  check "prints a polymorphic function" (contains out "fun ['T] (x: 'T) : 'T ->");
  check "prints an instantiation" (contains out "let f = id[Float] in");
  check "prints leto and raise" (contains out "leto o = raise 1 in")

let () =
  check "an unbound type variable is reported"
    (errors (fn {|{"e":"cast","ty":{"t":"tvar","name":"T"},"v":{"v":"var","x":"p"}}|}) <> []);
  check "a forall binds its variables"
    (errors {|{"decls":[{"d":"prim","name":"g","params":[{"t":"forall","vars":["a"],"body":{"t":"tvar","name":"a"}}],"ret":{"t":"top"}}]}|} = []);
  check "a pred given the wrong number of arguments is reported"
    (errors {|{"decls":[{"d":"pred","name":"P","params":["a"],"ty":{"t":"tvar","name":"a"}},
      {"d":"prim","name":"g","params":[{"t":"pred","name":"P"}],"ret":{"t":"top"}}]}|} <> []);
  check "a tracked raise reads as RaiseTE"
    (match read (fn {|{"e":"raise","tracked":true,"v":{"v":"var","x":"p"}}|}) with
     | [ Core.Fun { lam = { body = Core.RaiseTE (Core.Var "p"); _ }; _ } ] -> true
     | _ -> false);
  check "a raise without tracked is untracked"
    (match read (fn {|{"e":"raise","v":{"v":"var","x":"p"}}|}) with
     | [ Core.Fun { lam = { body = Core.Raise (Core.Var "p"); _ }; _ } ] -> true
     | _ -> false);
  check "prints a tracked raise"
    (contains (CorePrint.show_program (read (fn {|{"e":"raise","tracked":true,"v":{"v":"var","x":"p"}}|}))) "raise_TE p");
  check "a leto binds in its body"
    (errors (fn {|{"e":"leto","x":"o","rhs":{"e":"raise","v":{"v":"var","x":"p"}},"body":{"e":"val","v":{"v":"var","x":"o"}}}|}) = []);
  check "a global's name is in scope"
    (errors {|{"decls":[{"d":"global","name":"g","ty":{"t":"top"},"src":{"file":"a","line":1}},
      {"d":"fun","name":"f","src":{"file":"a","line":2},"lam":{"v":"lam","params":[],"ret":{"t":"top"},"body":{"e":"read","v":{"v":"var","x":"g"},"key":{"name":"contents"}}}}]}|} = [])

(* The JavaScript printer (goal 2). Running programs is test/diff.sh's job;
   these pin the names and value forms it relies on. *)
let () =
  check "a name that is an identifier keeps it" (CoreJs.mangle "total" = "total" && CoreJs.mangle "a$b" = "a$b");
  check "other names become readable identifiers"
    (CoreJs.mangle "main%file" = "main_file" && CoreJs.mangle "str.concat" = "str_concat" && CoreJs.mangle "%t1" = "t1");
  check "a reserved name is renamed" (CoreJs.mangle "class" = "class_" && CoreJs.mangle "this" = "self" && CoreJs.mangle "__x" = "$__x");
  check "different core names get different identifiers"
    (CoreJs.mangle "a.b" <> CoreJs.mangle "a%b" && CoreJs.mangle "a$d" <> CoreJs.mangle "a.d");
  let js = CoreJs.program (read (fn {|{"e":"new","tok":"Box","fields":[{"key":{"name":"v"},"mode":"mut","ty":{"t":"top"},"v":{"v":"var","x":"p"}}]}|})) in
  check "prints a tagged row with its tag" (contains js {|__row("Box", [["v", p]])|});
  let js = CoreJs.program (read (fn {|{"e":"new","tok":"Nil","fields":[]}|})) in
  check "prints a token's own row as the shared token value" (contains js {|__tok("Nil")|});
  let js = CoreJs.program (read (fn {|{"e":"raise","tracked":true,"v":{"v":"var","x":"p"}}|})) in
  check "prints a tracked raise as a throw of __TE" (contains js "throw new __TE(p)");
  let js = CoreJs.program (read (fn {|{"e":"cast","ty":{"t":"base","b":"Str"},"v":{"v":"var","x":"p"}}|})) in
  check "prints a cast as its own test" (contains js {|if (!(typeof p === "string")) throw new CastError("cast to Str failed");|});
  let js =
    CoreJs.program
      (read (fn {|{"e":"match","v":{"v":"var","x":"p"},"arms":[
        {"p":{"p":"type","ty":{"t":"token","tok":"Null"}},"body":{"e":"val","v":{"v":"num","n":0}}},
        {"p":{"p":"wild"},"body":{"e":"val","v":{"v":"num","n":1}}}]}|}))
  in
  check "prints a pattern as its own test" (contains js "if (p === null) {");
  check "prints no type interpreter" (not (contains js "__is"))

(* The backend split: the core names a primitive, and the JavaScript backend
   implements it (JsPrims). *)
let () =
  (* A primitive is printed only where code uses it. *)
  let prim extra =
    read
      ({|{"decls":[{"d":"prim","name":"lib.p","params":[],"ret":{"t":"top"}|} ^ extra
     ^ {|},{"d":"fun","name":"g","src":{"file":"a","line":1},"lam":{"v":"lam","params":[],"ret":{"t":"top"},"body":{"e":"val","v":{"v":"var","x":"lib.p"}}}}]}|}
      )
  in
  check "a core primitive's call prints inline" (contains (CoreJs.program (read program)) "return t1.toUpperCase();");
  check "a method runs on its receiver"
    (contains (CoreJs.program (prim {|,"host":{"k":"method","name":"padStart"}|})) {|(r, ...a) => r["padStart"](...a)|});
  check "a property is read from its receiver"
    (contains (CoreJs.program (prim {|,"host":{"k":"get","name":"size"}|})) {|(r) => r["size"]|});
  check "a global function is called by its path"
    (contains (CoreJs.program (prim {|,"host":{"k":"call","path":["Math","max"]}|})) {|(...a) => globalThis["Math"]["max"](...a)|});
  check "a global value is read by its path"
    (contains (CoreJs.program (prim {|,"host":{"k":"value","path":["Number","MAX_VALUE"]}|})) {|() => globalThis["Number"]["MAX_VALUE"]|});
  check "a library class is constructed"
    (contains (CoreJs.program (prim {|,"host":{"k":"new","name":"Map"}|})) {|(...a) => new globalThis["Map"](...a)|});
  check "a primitive the backend cannot run is not printed"
    (match CoreJs.program (prim "") with exception CoreJs.No_impl "lib.p" -> true | _ -> false);
  check "an unknown host form is malformed" (malformed {|{"decls":[{"d":"prim","name":"p","params":[],"ret":{"t":"top"},"host":{"k":"eval"}}]}|})

(* Readable output: a temporary used once is printed where it is used, when
   that keeps the order of every effect; operators keep their precedence. *)
let () =
  let open Core in
  let fl = Base Core.Number in
  let prim name n = Prim { name; tparams = []; params = List.init n (fun _ -> fl); rest = None; ret = fl; host = None } in
  let fn body = [ prim "num.add" 2; prim "num.mul" 2; prim "num.sub" 2; Fun { name = "f"; lam = { tparams = []; params = [ ("a", fl); ("b", fl) ]; ret = fl; body; rest = false }; src = { file = "a"; line = 1 } } ] in
  let app p args = App (Var p, args) in
  (* (a + b) * a: the sum needs brackets. *)
  let js = CoreJs.program (fn (Let ("%t1", app "num.add" [ Var "a"; Var "b" ], Let ("%t2", app "num.mul" [ Var "%t1"; Var "a" ], Val (Var "%t2"))))) in
  check "a value used once is printed where it is used" (contains js "return (a + b) * a;");
  (* a - (b - a): a right operand of equal precedence needs brackets. *)
  let js = CoreJs.program (fn (Let ("%t1", app "num.sub" [ Var "b"; Var "a" ], app "num.sub" [ Var "a"; Var "%t1" ]))) in
  check "a right operand keeps its brackets" (contains js "return a - (b - a);");
  (* let t1 = g() in let t2 = h() in k(t2, t1): taking t2 then t1 in would
     run h before g, so both are printed first. *)
  let g x = app x [] in
  let js = CoreJs.program (fn (Let ("%t1", g "g", Let ("%t2", g "h", app "k" [ Var "%t2"; Var "%t1" ])))) in
  check "a value is not moved past another effect" (contains js "const t1 = g();\n  const t2 = h();\n  return k(t2, t1);");
  let js = CoreJs.program (fn (Let ("%t1", g "g", Let ("%t2", g "h", app "k" [ Var "%t1"; Var "%t2" ])))) in
  check "values taken in in their order are printed in place" (contains js "return k(g(), h());");
  (* A source name keeps its variable. *)
  let js = CoreJs.program (fn (Let ("x", g "g", app "k" [ Var "x" ]))) in
  check "a name from the source keeps its variable" (contains js "const x = g();\n  return k(x);");
  check "a top-level function is a declaration" (contains js "function f(a, b) {");
  check "a number prints in its shortest form" (contains (CoreJs.program (fn (Val (Num 3.14)))) "return 3.14;")

(* Loops and join points stay in the function being printed (CoreJs, "loops
   and join points"), so a long loop does not overflow the stack. *)
let () =
  let open Core in
  let prog body = [ Fun { name = "f"; lam = { tparams = []; params = []; ret = Top; body; rest = false }; src = { file = "a"; line = 1 } } ] in
  let fl = Base Core.Number in
  let lam params body = { tparams = []; params; ret = Top; body; rest = false } in
  (* let rec loop = fun (i) -> match lt(i) with true -> loop(i) | _ -> undefined in loop(0) *)
  let loop_body = Match (Var "i", [ (PType (Lit (Core.LBool true)), App (Var "loop", [ Var "i" ])); (PWild, Val Undefined) ]) in
  let loop = LetRec ([ ("loop", Arrow ([ fl ], Top), lam [ ("i", fl) ] loop_body) ], App (Var "loop", [ Num 0. ])) in
  let js = CoreJs.program (prog loop) in
  check "a loop called once in tail position is a while loop" (contains js "let i = 0;\n  while (i === true) {");
  check "a loop is not a function" (not (contains js "loop("));
  (* The same, continuing from inside an if: the pass ends there anyway. *)
  let inner = Match (Var "j", [ (PType (Lit (Core.LBool true)), App (Var "loop", [ Var "i" ])); (PWild, Val Undefined) ]) in
  let body = Match (Var "i", [ (PType (Lit (Core.LBool true)), inner); (PWild, Val Undefined) ]) in
  let js = CoreJs.program (prog (LetRec ([ ("loop", Arrow ([ fl ], Top), lam [ ("i", fl) ] body) ], App (Var "loop", [ Num 0. ])))) in
  check "a loop's call of itself at the end of its body is not printed"
    (contains js "while (i === true) {\n    if (!(j === true)) {\n      return undefined;\n    }\n  }");
  (* let rec loop = fun (i) -> let k = fun () -> g() in match i with true -> loop(i) | _ -> k() in loop(0):
     the call of loop is inside k's block, so it continues the loop. *)
  let body = Let ("k", Val (Lam (lam [] (App (Var "g", [])))), Match (Var "i", [ (PType (Lit (Core.LBool true)), App (Var "loop", [ Var "i" ])); (PWild, App (Var "k", [])) ])) in
  let js = CoreJs.program (prog (LetRec ([ ("loop", Arrow ([ fl ], Top), lam [ ("i", fl) ] body) ], App (Var "loop", [ Num 0. ])))) in
  check "a loop's call of itself inside a block continues it" (contains js "if (i === true) {\n      continue;\n    }\n    return g();");
  let js = CoreJs.program (prog (LetRec ([ ("loop", Arrow ([ fl ], Top), lam [ ("i", fl) ] loop_body) ], Val (Var "loop")))) in
  check "a loop used as a value is a function whose body is a while loop"
    (contains js "const loop = (i) => {\n    while (i === true) {\n    }\n    return undefined;");
  let not_tail = App (Var "g", [ Var "loop" ]) in
  let js =
    CoreJs.program
      (prog (LetRec ([ ("loop", Arrow ([ fl ], Top), lam [ ("i", fl) ] (Let ("x", App (Var "loop", [ Var "i" ]), not_tail))) ], App (Var "loop", [ Num 0. ]))))
  in
  check "a function calling itself other than last is a function" (contains js "loop(i)" && not (contains js "while"));
  (* let j = fun (x) -> x in match p with true -> j(1) | _ -> j(2) *)
  let join = Let ("j", Val (Lam (lam [ ("x", fl) ] (Val (Var "x")))), Match (Var "p", [ (PType (Lit (Core.LBool true)), App (Var "j", [ Num 1. ])); (PWild, App (Var "j", [ Num 2. ])) ])) in
  let js = CoreJs.program (prog join) in
  check "a join point's call sets its parameter, and its body follows"
    (contains js "  let x;\n  if (p === true) {\n    x = 1;\n  } else {\n    x = 2;\n  }\n  return x;");
  (* let j = fun (x) -> x in let k = fun () -> j(3) in match p with true -> j(1) | _ -> k():
     the call j(1) is inside k's block, so it breaks out of j's. *)
  let join =
    Let ("j", Val (Lam (lam [ ("x", fl) ] (Val (Var "x")))),
      Let ("k", Val (Lam (lam [] (App (Var "j", [ Num 3. ])))), Match (Var "p", [ (PType (Lit (Core.LBool true)), App (Var "j", [ Num 1. ])); (PWild, App (Var "k", [])) ])))
  in
  let js = CoreJs.program (prog join) in
  check "a join point's call from inside another block breaks out of its block"
    (contains js "  let x;\n  j: {\n    if (p === true) {\n      x = 1;\n      break j;\n    }\n    x = 3;\n  }\n  return x;");
  (* let s = 0 in let i = 0 in let after = fun (s1, i1) -> s1 in
     let rec loop = fun (s2, i2) ->
       match lt(i2, n) with
       | true -> let s3 = add(s2, i2) in let i3 = add(i2, 1) in loop(s3, i3)
       | _ -> after(s2, i2)
     in loop(s, i) *)
  let prim name = Prim { name; tparams = []; params = [ fl; fl ]; rest = None; ret = fl; host = None } in
  let fn params body = [ prim "num.add"; prim "num.lt"; Fun { name = "f"; lam = lam (List.map (fun x -> (x, fl)) params) body; src = { file = "a"; line = 1 } } ] in
  let app p args = App (Var p, args) in
  let if_ c a b = Let ("%c", c, Match (Var "%c", [ (PType (Lit (Core.LBool true)), a); (PWild, b) ])) in
  let sum =
    Let ("s", Val (Num 0.), Let ("i", Val (Num 0.),
      Let ("after", Val (Lam (lam [ ("s%1", fl); ("i%1", fl) ] (Val (Var "s%1")))),
        LetRec ([ ("loop", Arrow ([ fl; fl ], Top), lam [ ("s%2", fl); ("i%2", fl) ]
          (if_ (app "num.lt" [ Var "i%2"; Var "n" ])
             (Let ("s%3", app "num.add" [ Var "s%2"; Var "i%2" ], Let ("i%3", app "num.add" [ Var "i%2"; Num 1. ], app "loop" [ Var "s%3"; Var "i%3" ])))
             (app "after" [ Var "s%2"; Var "i%2" ]))) ],
          app "loop" [ Var "s"; Var "i" ]))))
  in
  let js = CoreJs.program (fn [ "n" ] sum) in
  check "a variable a loop changes is one variable, assigned in place"
    (contains js "  let s = 0;\n  let i = 0;\n  while (i < n) {\n    s = s + i;\n    i = i + 1;\n  }\n  return s;");
  (* let rec loop = fun (a2, b2) -> match lt(a2, n) with true -> loop(b2, a2) | _ -> a2 in loop(a, b):
     the second assignment reads the variable the first sets. *)
  let swap =
    LetRec ([ ("loop", Arrow ([ fl; fl ], Top), lam [ ("a%2", fl); ("b%2", fl) ]
      (if_ (app "num.lt" [ Var "a%2"; Var "n" ]) (app "loop" [ Var "b%2"; Var "a%2" ]) (Val (Var "a%2")))) ],
      app "loop" [ Var "a"; Var "b" ])
  in
  let js = CoreJs.program (fn [ "a"; "b"; "n" ] swap) in
  check "a jump whose arguments read the variables it sets computes them first"
    (contains js "while (a < n) {\n    const __v1 = b;\n    const __v2 = a;\n    a = __v1;\n    b = __v2;\n  }");
  (* A function made in the loop reads its parameter: each pass binds it afresh. *)
  let closure =
    LetRec ([ ("loop", Arrow ([ fl ], Top), lam [ ("i%2", fl) ]
      (Let ("g", Val (Lam (lam [] (Val (Var "i%2")))),
        if_ (app "num.lt" [ Var "i%2"; Var "n" ]) (Let ("_", app "k" [ Var "g" ], app "loop" [ Var "i%2" ])) (Val Undefined)))) ],
      app "loop" [ Num 0. ])
  in
  let js = CoreJs.program (fn [ "n" ] closure) in
  check "a loop variable a function reads is a constant for each pass" (contains js "const i_2 = __loop_0;")

(* The runtime: a file gets the pieces its code names, and those they use. *)
let () =
  let open Core in
  let fn body = [ Fun { name = "f"; lam = { tparams = []; params = []; ret = Top; body; rest = false }; src = { file = "a"; line = 1 } } ] in
  let js = CoreJs.program (fn (Val (Num 1.))) in
  check "code that needs no runtime gets none" (not (contains js "__rt") && not (contains js "CastError"));
  let js = CoreJs.program (fn (New (Row.Tok "Box", []))) in
  check "a runtime piece brings the pieces it uses"
    (contains js "const __TAG = " && contains js "const __row = __rt.__row ??= " && contains js "const __tok = __rt.__tok ??= "
    && not (contains js "__keys"))

(* Classes: an instance has its class's prototype, with its brands and
   method slots hidden from enumeration. *)
let () =
  let cls = {|{"d":"class","name":"P","parent":{"class":"Q"},"hidden":["m"],"src":{"file":"a.ts","line":1}},{"d":"class","name":"Q","src":{"file":"a.ts","line":1}}|} in
  let init k mode ty v = Printf.sprintf {|{"key":{"name":"%s"},"mode":"%s","ty":%s,"v":%s}|} k mode ty v in
  let tok c = Printf.sprintf {|{"t":"token","tok":"%s"}|} c in
  let row =
    Printf.sprintf {|{"e":"let","x":"bp","rhs":{"e":"new","tok":"P","fields":[]},"body":{"e":"let","x":"bq","rhs":{"e":"new","tok":"Q","fields":[]},"body":{"e":"new","tok":"","fields":[%s,%s,%s,%s]}}}|}
      (init "is%P" "imm" (tok "P") {|{"v":"var","x":"bp"}|})
      (init "is%Q" "imm" (tok "Q") {|{"v":"var","x":"bq"}|})
      (init "x" "mut" {|{"t":"base","b":"Float"}|} {|{"v":"num","n":1}|})
      (init "m" "imm" {|{"t":"top"}|} {|{"v":"num","n":2}|})
  in
  let js =
    CoreJs.program
      (read (Printf.sprintf {|{"decls":[%s,{"d":"fun","name":"mk","src":{"file":"a.ts","line":1},"lam":{"v":"lam","params":[],"ret":{"t":"top"},"body":%s}}]}|} cls row))
  in
  check "a class prints as a class" (contains js "class P extends Q {}");
  check "a row with a class's brand is an instance of the class below the others"
    (contains js {|__inst(P, { x: 1 }, { "is%P": bp, "is%Q": bq, m: 2 })|})

(* A class extending a library class: its instances are the library
   constructor's objects, with the class's prototype. A getter's or setter's
   slot call prints as the property. *)
let () =
  let decls =
    {|{"d":"prim","name":"Map.new","params":[{"t":"top"}],"ret":{"t":"top"},"host":{"k":"new","name":"Map"}},
      {"d":"class","name":"Counter","parent":{"library":"Map"},"hidden":["bump"],"getters":["n"],"setters":["n"],"src":{"file":"a.ts","line":1}}|}
  in
  let fn name body = Printf.sprintf {|{"d":"fun","name":"%s","src":{"file":"a.ts","line":1},"lam":{"v":"lam","params":[{"x":"o","ty":{"t":"top"}}],"ret":{"t":"top"},"body":%s}}|} name body in
  let mk =
    {|{"e":"let","x":"t","rhs":{"e":"new","tok":"Counter","fields":[]},"body":{"e":"newWith","prim":"Map.new","args":[{"v":"str","s":"x"}],"fields":[
       {"key":{"name":"is%Counter"},"mode":"imm","ty":{"t":"token","tok":"Counter"},"v":{"v":"var","x":"t"}},
       {"key":{"name":"hits"},"mode":"mut","ty":{"t":"top"},"v":{"v":"num","n":0}}]}}|}
  in
  let get = {|{"e":"let","x":"%g","rhs":{"e":"read","v":{"v":"var","x":"o"},"key":{"name":"get%n"}},"body":{"e":"app","f":{"v":"var","x":"%g"},"args":[]}}|} in
  let set =
    {|{"e":"let","x":"%s","rhs":{"e":"read","v":{"v":"var","x":"o"},"key":{"name":"set%n"}},"body":{"e":"let","x":"_","rhs":{"e":"app","f":{"v":"var","x":"%s"},"args":[{"v":"num","n":3}]},"body":{"e":"val","v":{"v":"undefined"}}}}|}
  in
  let js = CoreJs.program (read (Printf.sprintf {|{"decls":[%s,%s,%s,%s]}|} decls (fn "mk" mk) (fn "get" get) (fn "set" set))) in
  check "a class extending a library class extends it" (contains js "class Counter extends Map {");
  check "its instance is the library constructor's object, with the class's prototype"
    (contains js {|__extend(Reflect.construct(Map, ["x"], Counter), { hits: 0 }, { "is%Counter": t })|});
  check "a class's getter and setter reach the instance's slots"
    (contains js {|get n() { return this["get%n"](); }|} && contains js {|set n(v) { this["set%n"](v); }|});
  check "a getter's slot call prints as the property" (contains js "return o.n;");
  check "a setter's slot call prints as an assignment" (contains js "o.n = 3;")

(* Skipped functions' original code, and modules. *)
let () =
  let skipped original = {|{"d":"skipped","name":"s","reason":"r","src":{"file":"a.ts","line":1},"original":|} ^ original ^ "}" in
  let js =
    CoreJs.program
      (read
         ({|{"decls":[{"d":"global","name":"n","ty":{"t":"top"},"src":{"file":"a.ts","line":1}},|}
         ^ skipped {|{"js":"(function s() { return __tshl_ref_0.contents + __tshl_ref_1(2); })","refs":[{"name":"n"},{"module":"pkg","path":["f"]}],"self":false}|}
         ^ "]}"))
  in
  check "original code runs in place of a stub" (contains js "const s = (function s() {" && not (contains js "__skipped(\"s\")"));
  check "original code reaches a cell through its core name" (contains js "n.contents + ");
  check "original code calls a package member as tsc does, with no this" (contains js "(0, __pkg0[\"f\"])(2)");
  check "a package original code uses is required" (contains js "const __pkg0 = require(\"pkg\");");
  let js = CoreJs.program (read ({|{"decls":[|} ^ skipped {|{"js":"(function m() { return this.x; })","refs":[],"self":true}|} ^ "]}")) in
  check "a method's original code gets its receiver as this" (contains js "(__this, ...__args) => ((function m() { return this.x; })).apply(__this, __args)");
  (* Two modules: b exports a function, a cell, a class, and an enum; a
     imports b. *)
  let fn name file = Printf.sprintf {|{"d":"fun","name":"%s","src":{"file":"%s","line":1},"lam":{"v":"lam","params":[],"ret":{"t":"top"},"body":{"e":"val","v":{"v":"num","n":1}}}}|} name file in
  let modules format =
    read
      (Printf.sprintf
         {|{"decls":[%s,%s,%s,{"d":"global","name":"count","ty":{"t":"top"},"src":{"file":"b.ts","line":1}},
           {"d":"module","file":"b.ts","root":"/p","out":"out/b.js","format":"%s","imports":[],
            "exports":[{"name":"f","value":{"name":"f"}},{"name":"count","cell":"count"},{"name":"C","class":"C"},{"name":"E","enum":[["A",0],["B","b"]]}]},
           {"d":"module","file":"a.ts","root":"/p","out":"out/a.js","format":"%s","imports":[{"file":"b.ts"}],"exports":[],"main":"main%%a"}]}|}
         (fn "f" "b.ts") (fn "C%new" "b.ts" ^ {|,{"d":"class","name":"C","src":{"file":"b.ts","line":1}}|})
         {|{"d":"fun","name":"main%a","src":{"file":"a.ts","line":1},"lam":{"v":"lam","params":[],"ret":{"t":"top"},"body":{"e":"app","f":{"v":"var","x":"f"},"args":[]}}}|}
         format format)
  in
  let files = CoreJs.modules (modules "cjs") in
  let b = List.assoc "/p/out/b.js" files and a = List.assoc "/p/out/a.js" files in
  check "each module is written where tsc would write it" (List.length files = 2);
  check "a CommonJS module exports a function" (contains b {|Object.defineProperty(exports, "f", { enumerable: true, get: () => f });|});
  check "a CommonJS module exports a cell's contents, live" (contains b {|get: () => count.contents|});
  check "an exported class builds its instances with its new function" (contains b "class C {\n  constructor(...a) {\n    const o = C_new(...a);");
  check "an instance outside code builds has new.target's prototype" (contains b "Object.setPrototypeOf(o, new.target.prototype);");
  check "a CommonJS module exports the class itself" (contains b {|get: () => C });|});
  check "an exported numeric enum maps back from values" (contains b {|"A": 0, "0": "A", "B": "b"|});
  check "a module reaches another's names through its link object" (contains a {|const __m0 = require("./b.js").__tshl;|} && contains a "__m0.f()");
  check "a module runs its main last" (contains a "main_a();\n" && not (contains b "main_"));
  let files = CoreJs.modules (modules "esm") in
  let b = List.assoc "/p/out/b.js" files and a = List.assoc "/p/out/a.js" files in
  check "an ES module imports another's link object" (contains a {|import { __tshl as __m0 } from "./b.js";|});
  check "an ES module exports a function by name" (contains b "export { f };");
  check "an ES module exports a cell as a live binding" (contains b "export { __live_count as count };" && contains b "set contents(x) { __live_count = x; }")

let () =
  Printf.printf "core: %d/%d passed\n" (!total - !failures) !total;
  if !failures > 0 then exit 1
