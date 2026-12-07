(* The printed run-time tests agree with the checker (goal 2).

   A cast to D gives its value the type A & D, and a match arm that fails
   leaves A & !D, so a test must accept exactly the values of D. This builds
   JavaScript values whose core types are known, and for each discriminant
   type the checker lets a test name on that type (CoreCheck.test_allowed),
   asks the checker whether the value is in D: yes when its type is below D,
   no when the two are disjoint. Then node runs the test CoreJs prints, and
   the answers must agree. A pair where the type is too coarse to say is not
   compared. Needs node; without it, the test reports a skip. *)

open Ts_hoare_logic
open Core

let str = Base Ty.String
let float = Base Ty.Number
let lit s = Lit (Ty.LStr s)
let num n = Lit (Ty.LNum n)
let tok c = Token (Row.Tok c)
let anon = Token Row.Anon
let te = Token te_token
let field ?(mode = Imm) k ty = { key = Row.Name k; mode; ty }
let pos ?(mode = Imm) i ty = { key = Row.Pos i; mode; ty }
let row ?(closed = false) fs = Row { kind = (if closed then Row.Closed else Row.Open); fields = fs }
let ro k ty = field ~mode:Ro k ty
let rpos i ty = pos ~mode:Ro i ty

(* JavaScript that builds a value, and the value's type in the core. *)
let values =
  [
    ("1", num 1.);
    ("\"a\"", lit "a");
    ("\"\"", lit "");
    ("true", Lit (Ty.LBool true));
    ("null", null_ty);
    ("undefined", undefined_ty);
    ("__row(\"\", [[\"a\", 1]])", And (anon, row ~closed:true [ field "a" (num 1.) ]));
    ("__row(\"\", [[\"a\", \"x\"], [\"b\", 2]])", And (anon, row ~closed:true [ field "a" (lit "x"); field "b" (num 2.) ]));
    (* A mut field: its contents are "circle", its type Str. *)
    ("__row(\"\", [[\"k\", \"circle\"]])", And (anon, row ~closed:true [ field ~mode:Mut "k" str ]));
    ("__row(\"\", [[\"is%Dog\", __tok(\"Dog\")], [\"breed\", \"lab\"]])",
      And (anon, row ~closed:true [ field "is%Dog" (tok "Dog"); field ~mode:Mut "breed" str ]));
    ("[1, \"x\"]", And (tok "Array", row ~closed:true [ pos 0 (num 1.); pos 1 (lit "x") ]));
    ("[1, 2]", And (tok "Array", row [ field ~mode:Mut "%elem" float ]));
    ("[]", And (tok "Array", And (row ~closed:true [], row [ field ~mode:Mut "%elem" float ])));
    ("({})", And (anon, row [ field ~mode:Mut "%elem" float ]));
    ("new Error(\"x\")", And (anon, row [ field "is%Error" (tok "Error") ]));
    ("new Map()", And (anon, row [ field "is%Map" (tok "Map"); field ~mode:Mut "%K" str; field ~mode:Mut "%V" float ]));
    ("((x) => x)", Arrow ([ float ], float));
    ("__row(\"UE\", [[0, \"e\"]])", And (Token ue_token, row ~closed:true [ pos 0 (lit "e") ]));
    ("__row(\"TE\", [[0, 1]])", And (te, row ~closed:true [ pos 0 (num 1.) ]));
    ("__tok(\"Nil\")", And (tok "Nil", row ~closed:true []));
  ]

(* The discriminant types to test them against. *)
let types =
  [
    Top; Bot; str; float; Base Ty.Boolean; lit "a"; num 1.; Lit (Ty.LBool true);
    null_ty; undefined_ty; Not (Or (null_ty, undefined_ty)); anon; tok "Array"; Token ue_token; te; tok "Nil";
    row [];
    And (row [], Not undefined_ty);
    row [ ro "a" float ];
    row [ ro "a" (num 1.) ];
    row ~closed:true [ ro "a" float ];
    row [ ro "k" (Not te) ];
    row [ ro "k" (lit "circle") ];
    row [ field "is%Dog" (tok "Dog") ];
    row [ field "is%Error" (tok "Error") ];
    row [ field "is%Map" (tok "Map") ];
    And (tok "Array", row ~closed:true [ rpos 0 float; rpos 1 str ]);
    And (tok "Array", row ~closed:true []);
    And (anon, row [ ro "breed" str ]);
    And (Token ue_token, row [ rpos 0 (Not te) ]);
    Arrow ([], Top);
  ]

let () =
  let ctx = CoreSub.make [] in
  let cases = Buffer.create 4096 in
  let compared = ref 0 and refused = ref 0 and open_ = ref 0 in
  List.iter
    (fun (js, a) ->
      List.iter
        (fun d ->
          if not (CoreCheck.test_allowed [] a d) then incr refused
          else
            let expected =
              if CoreSub.sub ctx a d then Some true else if CoreSub.is_empty ctx (And (a, d)) then Some false else None
            in
            match expected with
            | None -> incr open_
            | Some b ->
                incr compared;
                Buffer.add_string cases
                  (Printf.sprintf "  [() => %s, (v) => %s, %b, %s],\n" js (CoreJs.test "v" d) b
                     (CoreJs.js_string (js ^ " in " ^ CorePrint.show_ty d))))
        types)
    values;
  let program =
    CoreJs.prelude ^ "const cases = [\n" ^ Buffer.contents cases
    ^ "];\nlet bad = 0;\nfor (const [mk, test, want, what] of cases) {\n  const got = !!test(mk());\n"
    ^ "  if (got !== want) { bad++; console.log(\"FAIL  \" + what + \": checker says \" + want + \", test says \" + got); }\n}\n"
    ^ "process.exit(bad ? 1 : 0);\n"
  in
  let file = Filename.temp_file "runtime" ".js" in
  Out_channel.with_open_text file (fun oc -> output_string oc program);
  if Sys.command "command -v node >/dev/null 2>&1" <> 0 then print_endline "runtime tests: skipped, node not found"
  else
    let status = Sys.command ("node " ^ Filename.quote file) in
    Printf.printf "runtime tests: %d compared, %d pairs the checker refuses to test, %d too coarse to compare%s\n" !compared
      !refused !open_ (if status = 0 then ", all agree" else "");
    if status <> 0 then exit 1
