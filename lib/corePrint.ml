(* Printing the core in the paper's notation, for reading and for golden
   tests. *)

open Core

let show_base = function Number -> "Float" | String -> "Str" | Boolean -> "Bool"
let show_mode = function Imm -> "" | Mut -> "mut " | Ro -> "ro "

let show_lit = function
  | LStr s -> Printf.sprintf "%S" s
  | LNum n -> Printf.sprintf "%g" n
  | LBool b -> string_of_bool b

let rec show_ty = function
  | Arrow _ as t -> show_arrow t
  | Forall (vs, t) -> "forall " ^ String.concat " " (List.map show_tvar vs) ^ ". " ^ show_ty t
  | t -> show_or t

and show_tvar v = "'" ^ v

and show_arrow = function
  | Arrow (ps, r) -> "(" ^ String.concat ", " (List.map show_ty ps) ^ ") -> " ^ show_atom r
  | t -> show_ty t

and show_or = function Or (a, b) -> show_or a ^ " | " ^ show_or b | t -> show_and t
and show_and = function And (a, b) -> show_and a ^ " & " ^ show_and b | t -> show_not t
and show_not = function Not a -> "!" ^ show_atom a | t -> show_atom t

and show_atom = function
  | Top -> "Top"
  | Bot -> "Bot"
  | Base b -> show_base b
  | Lit l -> show_lit l
  | Token (Row.Tok "Null") -> "null"
  | Token (Row.Tok "Undefined") -> "undefined"
  | Token t -> Row.show_token t
  | Row { kind; fields } ->
      let field f = show_mode f.mode ^ Row.show_label f.key ^ ": " ^ show_ty f.ty in
      let body = String.concat ", " (List.map field fields) in
      (match kind with Row.Open -> "{" ^ body ^ "}" | Row.Closed -> "{" ^ body ^ "}_c")
  | Pred (n, []) -> n
  | Pred (n, args) -> n ^ "[" ^ String.concat ", " (List.map show_ty args) ^ "]"
  | TVar v -> show_tvar v
  | (Arrow _ | And _ | Or _ | Not _ | Forall _) as t -> "(" ^ show_ty t ^ ")"

let show_value_atom = function
  | Var x -> x
  | Num n -> Printf.sprintf "%g" n
  | Str s -> Printf.sprintf "%S" s
  | Bool b -> string_of_bool b
  | Null -> "null"
  | Undefined -> "undefined"
  | Lam _ -> "<fun>"

let show_params ?(rest = false) ps =
  let n = List.length ps in
  String.concat ", " (List.mapi (fun i (x, t) -> (if rest && i = n - 1 then "..." else "") ^ x ^ ": " ^ show_ty t) ps)

let rec show_pattern = function
  | PWild -> "_"
  | PVar x -> x
  | PType t -> show_atom t
  | PTyped (x, t) -> x ^ ": " ^ show_atom t
  | PFields (tok, fs) ->
      let head = match tok with None -> "_" | Some t -> Row.show_token t in
      let f (k, p) = Row.show_label k ^ " = " ^ show_pattern p in
      head ^ "(" ^ String.concat ", " (List.map f fs) ^ ")"

(* An expression, indented [n] levels. Lets run down the page, one per line,
   so a translated block reads top to bottom like the source. *)
let rec show_expr n e =
  let pad = String.make (2 * n) ' ' in
  match e with
  | Let (x, rhs, body) ->
      pad ^ "let " ^ x ^ " =" ^ show_rhs n rhs ^ " in\n" ^ show_expr n body
  | Leto (x, rhs, body) ->
      pad ^ "leto " ^ x ^ " =" ^ show_rhs n rhs ^ " in\n" ^ show_expr n body
  | LetRec (binds, body) ->
      let bind (f, t, l) =
        pad ^ "let rec " ^ f ^ " : " ^ show_ty t ^ " =\n" ^ show_lam (n + 1) l
      in
      String.concat "\n" (List.map bind binds) ^ " in\n" ^ show_expr n body
  | Match (v, arms) ->
      let arm (p, body) = pad ^ "| " ^ show_pattern p ^ " ->\n" ^ show_expr (n + 1) body in
      pad ^ "match " ^ show_value_atom v ^ " with\n" ^ String.concat "\n" (List.map arm arms)
  | e -> pad ^ show_simple e

(* The right-hand side of a let: on the same line when it is short. *)
and show_rhs n = function
  | (Let _ | LetRec _ | Match _ | Leto _) as e -> "\n" ^ show_expr (n + 1) e ^ "\n" ^ String.make (2 * n) ' '
  | Val (Lam l) -> "\n" ^ show_lam (n + 1) l ^ "\n" ^ String.make (2 * n) ' '
  | e -> " " ^ show_simple e

and show_simple = function
  | Val v -> show_value_atom v
  | App (f, args) -> show_value_atom f ^ "(" ^ String.concat ", " (List.map show_value_atom args) ^ ")"
  | AppSpread (f, args) ->
      let n = List.length args in
      show_value_atom f ^ "("
      ^ String.concat ", " (List.mapi (fun i a -> (if i = n - 1 then "..." else "") ^ show_value_atom a) args)
      ^ ")"
  | New (tok, inits) ->
      let init i =
        show_mode i.imode ^ Row.show_label i.ikey ^ ": " ^ show_ty i.ity ^ " = "
        ^ show_value_atom i.ivalue
      in
      let tag = match tok with Row.Anon -> [] | t -> [ "%tag: " ^ Row.show_token t ] in
      "{" ^ String.concat ", " (tag @ List.map init inits) ^ "}"
  | NewWith (c, tys, args, inits) ->
      let init i =
        show_mode i.imode ^ Row.show_label i.ikey ^ ": " ^ show_ty i.ity ^ " = "
        ^ show_value_atom i.ivalue
      in
      let targs = match tys with [] -> "" | ts -> " [" ^ String.concat ", " (List.map show_ty ts) ^ "]" in
      c ^ targs ^ "(" ^ String.concat ", " (List.map show_value_atom args) ^ ") with {" ^ String.concat ", " (List.map init inits) ^ "}"
  | Read (v, k) -> show_value_atom v ^ "." ^ Row.show_label k
  | Write (v, k, w) -> show_value_atom v ^ "." ^ Row.show_label k ^ " := " ^ show_value_atom w
  | Cast (t, v) -> "<" ^ show_ty t ^ "> " ^ show_value_atom v
  | Poly (v, a, ts) ->
      "Λ'" ^ a ^ ". " ^ show_value_atom v ^
      (if ts = [] then "" else "[" ^ String.concat ", " (List.map show_ty ts) ^ "]")
  | TApp (v, ts) -> show_value_atom v ^ "[" ^ String.concat ", " (List.map show_ty ts) ^ "]"
  | Raise v -> "raise " ^ show_value_atom v
  | RaiseTE v -> "raise_TE " ^ show_value_atom v
  | (Let _ | LetRec _ | Match _ | Leto _) as e -> show_expr 0 e

and show_lam n l =
  let pad = String.make (2 * n) ' ' in
  let tparams = match l.tparams with [] -> "" | vs -> "[" ^ String.concat ", " (List.map show_tvar vs) ^ "] " in
  pad ^ "fun " ^ tparams ^ "(" ^ show_params ~rest:l.rest l.params ^ ") : " ^ show_ty l.ret ^ " ->\n" ^ show_expr (n + 1) l.body

let show_decl = function
  | Pred { name; params; ty } ->
      let ps = match params with [] -> "" | vs -> "[" ^ String.concat ", " (List.map show_tvar vs) ^ "]" in
      "pred " ^ name ^ ps ^ " = " ^ show_ty ty
  | Prim { name; tparams; params; rest; ret } ->
      let ps = List.map show_ty params @ match rest with None -> [] | Some t -> [ "..." ^ show_ty t ] in
      let quant = match tparams with [] -> "" | vs -> "forall " ^ String.concat " " (List.map show_tvar vs) ^ ". " in
      "prim " ^ name ^ " : " ^ quant ^ "(" ^ String.concat ", " ps ^ ") -> " ^ show_atom ret
  | Global { name; ty; src } ->
      Printf.sprintf "-- %s:%d\nglobal %s : {mut contents: %s}" src.file src.line name (show_ty ty)
  | Fun { name; lam; src } ->
      Printf.sprintf "-- %s:%d\nlet rec %s =\n%s" src.file src.line name (show_lam 1 lam)
  | Skipped { name; ty; reason; src; original } ->
      Printf.sprintf "-- %s:%d\nskipped %s : %s  -- %s%s" src.file src.line name
        (match ty with None -> "?" | Some t -> show_ty t)
        reason
        (if original = None then "" else "; runs its original code")
  | Class c ->
      let parent = match c.parent with None -> "" | Some (Program_class p | Library_class p) -> " extends " ^ p in
      let list what = function [] -> "" | xs -> "; " ^ what ^ " " ^ String.concat ", " xs in
      Printf.sprintf "-- %s:%d\nclass %s%s%s%s%s%s" c.csrc.file c.csrc.line c.cname parent (list "hidden" c.hidden) (list "getters" c.getters)
        (list "setters" c.setters)
        (if c.coriginal = None then "" else "; runs its original code")
  | Module m ->
      let import = function Of_file f -> f | Of_module m -> "\"" ^ m ^ "\"" in
      let ref_ = function
        | Core_name n -> n
        | External { modul; path } -> String.concat "." (("\"" ^ modul ^ "\"") :: path)
        | Token_of c -> "tok(" ^ c ^ ")"
        | Brand_test c -> "is " ^ c
      in
      let export e =
        e.ename ^ " = "
        ^
        match e.what with
        | Is_value r -> ref_ r
        | Is_cell c -> c ^ ".contents"
        | Is_class c -> "class " ^ c
        | Is_enum _ -> "enum"
      in
      Printf.sprintf "module %s -> %s (%s)%s%s%s" m.file m.out
        (match m.format with Script -> "script" | Cjs -> "CommonJS" | Esm -> "ES module")
        (match m.imports with [] -> "" | is -> "\n  imports " ^ String.concat ", " (List.map import is))
        (match m.exports with [] -> "" | es -> "\n  exports " ^ String.concat ", " (List.map export es))
        (match m.main with None -> "" | Some n -> "\n  runs " ^ n)

let show_program (p : program) = String.concat "\n\n" (List.map show_decl p) ^ "\n"
