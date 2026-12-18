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
  check "mangles core names into JavaScript names"
    (CoreJs.mangle "main%file" = "v_main$pfile" && CoreJs.mangle "str.concat" = "v_str$dconcat"
     && CoreJs.mangle "a$b" = "v_a$$b" && CoreJs.mangle "%t1" = "v_$pt1");
  check "mangled names of different core names differ"
    (CoreJs.mangle "a.b" <> CoreJs.mangle "a%b" && CoreJs.mangle "a$d" <> CoreJs.mangle "a.d");
  let js = CoreJs.program (read (fn {|{"e":"new","tok":"Box","fields":[{"key":{"name":"v"},"mode":"mut","ty":{"t":"top"},"v":{"v":"var","x":"p"}}]}|})) in
  check "prints a tagged row with its tag" (contains js {|__row("Box", [["v", v_p]])|});
  let js = CoreJs.program (read (fn {|{"e":"new","tok":"Nil","fields":[]}|})) in
  check "prints a token's own row as the shared token value" (contains js {|__tok("Nil")|});
  let js = CoreJs.program (read (fn {|{"e":"raise","tracked":true,"v":{"v":"var","x":"p"}}|})) in
  check "prints a tracked raise as a throw of __TE" (contains js "throw new __TE(v_p)");
  let js = CoreJs.program (read (fn {|{"e":"cast","ty":{"t":"base","b":"Str"},"v":{"v":"var","x":"p"}}|})) in
  check "prints a cast as its own test" (contains js {|if (!(typeof v_p === "string")) throw new CastError("cast to Str failed");|});
  let js =
    CoreJs.program
      (read (fn {|{"e":"match","v":{"v":"var","x":"p"},"arms":[
        {"p":{"p":"type","ty":{"t":"token","tok":"Null"}},"body":{"e":"val","v":{"v":"num","n":0}}},
        {"p":{"p":"wild"},"body":{"e":"val","v":{"v":"num","n":1}}}]}|}))
  in
  check "prints a pattern as its own test" (contains js "if (v_p === null) {");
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
  check "a core primitive runs from the backend's table" (contains (CoreJs.program (read program)) "(s) => s.toUpperCase()");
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

(* Loops and join points stay in the function being printed (CoreJs, "loops
   and join points"), so a long loop does not overflow the stack. *)
let () =
  let open Core in
  let prog body = [ Fun { name = "f"; lam = { tparams = []; params = []; ret = Top; body; rest = false }; src = { file = "a"; line = 1 } } ] in
  let fl = Base Ty.Number in
  let lam params body = { tparams = []; params; ret = Top; body; rest = false } in
  (* let rec loop = fun (i) -> match lt(i) with true -> loop(i) | _ -> undefined in loop(0) *)
  let loop_body = Match (Var "i", [ (PType (Lit (Ty.LBool true)), App (Var "loop", [ Var "i" ])); (PWild, Val Undefined) ]) in
  let loop = LetRec ([ ("loop", Arrow ([ fl ], Top), lam [ ("i", fl) ] loop_body) ], App (Var "loop", [ Num 0. ])) in
  let js = CoreJs.program (prog loop) in
  check "a loop called once in tail position is a while loop" (contains js "__Lv_loop: while (true) {");
  check "a loop's call of itself continues it" (contains js "continue __Lv_loop;");
  check "a loop is not a function" (not (contains js "v_loop("));
  let js = CoreJs.program (prog (LetRec ([ ("loop", Arrow ([ fl ], Top), lam [ ("i", fl) ] loop_body) ], Val (Var "loop")))) in
  check "a loop used as a value is a function whose body is a while loop"
    (contains js "const v_loop = ((__a0v_loop) => {\n__Lv_loop: while (true) {");
  let not_tail = App (Var "g", [ Var "loop" ]) in
  let js =
    CoreJs.program
      (prog (LetRec ([ ("loop", Arrow ([ fl ], Top), lam [ ("i", fl) ] (Let ("x", App (Var "loop", [ Var "i" ]), not_tail))) ], App (Var "loop", [ Num 0. ]))))
  in
  check "a function calling itself other than last is a function" (contains js "v_loop(v_i)" && not (contains js "while"));
  (* let j = fun (x) -> x in match p with true -> j(1) | _ -> j(2) *)
  let join = Let ("j", Val (Lam (lam [ ("x", fl) ] (Val (Var "x")))), Match (Var "p", [ (PType (Lit (Ty.LBool true)), App (Var "j", [ Num 1. ])); (PWild, App (Var "j", [ Num 2. ])) ])) in
  let js = CoreJs.program (prog join) in
  check "a join point is a labeled block" (contains js "__Lv_j: {");
  check "a join point's call breaks out of its block" (contains js "__a0v_j = 1;\nbreak __Lv_j;");
  check "a join point's body follows its block" (contains js "}\nconst v_x = __a0v_j;\nreturn v_x;")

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
  check "original code runs in place of a stub" (contains js "const v_s = (function s() {" && not (contains js "__skipped(\"s\")"));
  check "original code reaches a cell through its core name" (contains js "v_n.contents");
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
         (fn "f" "b.ts") (fn "C%new" "b.ts")
         {|{"d":"fun","name":"main%a","src":{"file":"a.ts","line":1},"lam":{"v":"lam","params":[],"ret":{"t":"top"},"body":{"e":"app","f":{"v":"var","x":"f"},"args":[]}}}|}
         format format)
  in
  let files = CoreJs.modules (modules "cjs") in
  let b = List.assoc "/p/out/b.js" files and a = List.assoc "/p/out/a.js" files in
  check "each module is written where tsc would write it" (List.length files = 2);
  check "a CommonJS module exports a function" (contains b {|Object.defineProperty(exports, "f", { enumerable: true, get: () => v_f });|});
  check "a CommonJS module exports a cell's contents, live" (contains b {|get: () => v_count.contents|});
  check "an exported class is a class outside the program" (contains b "class C {\n  constructor(...a) { return v_C$pnew(...a); }");
  check "an exported class's instanceof tests its brand" (contains b "static [Symbol.hasInstance](v)");
  check "an exported numeric enum maps back from values" (contains b {|"A": 0, "0": "A", "B": "b"|});
  check "a module reaches another's names through its link object" (contains a {|const __m0 = require("./b.js").__tshl;|} && contains a "__m0.v_f()");
  check "a module runs its main last" (contains a "v_main$pa();\n" && not (contains b "v_main"));
  let files = CoreJs.modules (modules "esm") in
  let b = List.assoc "/p/out/b.js" files and a = List.assoc "/p/out/a.js" files in
  check "an ES module imports another's link object" (contains a {|import { __tshl as __m0 } from "./b.js";|});
  check "an ES module exports a function by name" (contains b "export { v_f as f };");
  check "an ES module exports a cell as a live binding" (contains b "export { __live_v_count as count };" && contains b "set contents(x) { __live_v_count = x; }")

let () =
  Printf.printf "core: %d/%d passed\n" (!total - !failures) !total;
  if !failures > 0 then exit 1
