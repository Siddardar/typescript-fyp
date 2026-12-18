(* Printing the core as JavaScript, to run it.
 
   The point is to run a translated program next to the original and compare
   what they print: a differential test of the translation (goal 2). So the
   output aims to behave as the original JavaScript does, value for value:

   - a row is a JavaScript object, and a tuple, a row tagged Array with only
     positional keys, is an array, as it is at run time in the original;
   - a row's token and its brand fields (is%C) are non-enumerable, so
     console.log shows only the fields the original object has;
   - null and undefined are themselves;
   - raise is throw; raise_TE throws a wrapper that leto turns back into the
     row TE(v), and an untracked exception becomes UE(v);
   - a cast that fails throws CastError;
   - type abstraction and instantiation are erased.

   It prints only a program CoreCheck has accepted (bin/main.ml refuses the
   rest). What the checker could not prove is already a cast in the core, and
   each cast, like each pattern of a match, prints as its own test: tokens,
   base types, literals, and rows' fields, the discriminant types a cast may
   name. The runtime is only what JavaScript lacks: rows' tags, tokens,
   tracked exceptions, and stubs for skipped functions.

   Each core expression is compiled to statements that deliver its value to a
   destination: returned, assigned to a variable, or dropped. *)

open Core

(* --- names ---------------------------------------------------------------- *)

(* A core name as a JavaScript identifier. Every name gets the prefix v_, and
   the characters a core name may hold but an identifier may not are escaped,
   with $ itself escaped first, so the mapping is injective: x$1 and x%1 stay
   apart. *)
let mangle name =
  let b = Buffer.create (String.length name + 2) in
  Buffer.add_string b "v_";
  String.iter
    (fun c ->
      match c with
      | '$' -> Buffer.add_string b "$$"
      | '%' -> Buffer.add_string b "$p"
      | '.' -> Buffer.add_string b "$d"
      | '#' -> Buffer.add_string b "$h"
      | '/' -> Buffer.add_string b "$s"
      | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' -> Buffer.add_char b c
      | c -> Buffer.add_string b (Printf.sprintf "$%02x" (Char.code c)))
    name;
  Buffer.contents b

(* How the module being printed reaches names it does not define: each core
   name defined in another module, as an expression. *)
let foreign : (string, string) Hashtbl.t = Hashtbl.create 16

let name_js x = match Hashtbl.find_opt foreign x with Some e -> e | None -> mangle x

let js_string s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\r' -> Buffer.add_string b "\\r"
      | '\t' -> Buffer.add_string b "\\t"
      | c when Char.code c < 0x20 -> Buffer.add_string b (Printf.sprintf "\\u%04x" (Char.code c))
      | c -> Buffer.add_char b c)
    s;
  Buffer.add_char b '"';
  Buffer.contents b

let js_number f =
  if Float.is_integer f && Float.abs f < 1e15 then Printf.sprintf "%.0f" f
  else Printf.sprintf "%.17g" f

(* --- types, as run-time tests ------------------------------------------------ *)

let key_js = function
  | Row.Name f | Row.Composite (f, _) -> js_string f
  | Row.Pos i -> string_of_int i

let access o = function
  | Row.Name f | Row.Composite (f, _) -> o ^ "[" ^ js_string f ^ "]"
  | Row.Pos i -> o ^ "[" ^ string_of_int i ^ "]"

(* The function testing a value against a named type, so a recursive pred is
   a recursive function. Only the preds a test names get one: the rest may
   have mut fields, which no test may read (Corollary 6.5). *)
let used_preds : (string, unit) Hashtbl.t = Hashtbl.create 8

let pred_test name =
  Hashtbl.replace used_preds name ();
  mangle ("%is." ^ name)

let is_object s = "(typeof " ^ s ^ " === \"object\" && " ^ s ^ " !== null)"

(* A JavaScript test of whether the value [s] is in type t. [s] is a variable
   or a read from one, so repeating it repeats no work. Only discriminant
   types reach casts and patterns (CoreCheck); a function type is tested as
   "is a function", and a type variable is not tested. *)
let rec test s t =
  match t with
  | Top | TVar _ | Forall _ -> "true"
  | Bot -> "false"
  | Base Ty.Number -> "typeof " ^ s ^ " === \"number\""
  | Base Ty.String -> "typeof " ^ s ^ " === \"string\""
  | Base Ty.Boolean -> "typeof " ^ s ^ " === \"boolean\""
  | Lit (Ty.LStr x) -> s ^ " === " ^ js_string x
  | Lit (Ty.LNum n) -> s ^ " === " ^ (if n < 0. then "(" ^ js_number n ^ ")" else js_number n)
  | Lit (Ty.LBool b) -> s ^ " === " ^ string_of_bool b
  | Token (Row.Tok "Null") -> s ^ " === null"
  | Token (Row.Tok "Undefined") -> s ^ " === undefined"
  | Token (Row.Tok "Array") -> "Array.isArray(" ^ s ^ ")"
  | Token Row.Anon -> "(" ^ is_object s ^ " && !Array.isArray(" ^ s ^ ") && !(__TAG in " ^ s ^ "))"
  | Token (Row.Tok c) ->
      (* A library class's instance has no tag, but is an instance of the
         class of that name. *)
      Printf.sprintf "(%s && (%s[__TAG] === %s || (typeof globalThis[%s] === \"function\" && %s instanceof globalThis[%s])))"
        (is_object s) s (js_string c) (js_string c) s (js_string c)
  | Row { kind; fields } ->
      let field (f : field) =
        match f.key with
        | Row.Name k when String.length k > 3 && String.sub k 0 3 = "is%" ->
            (* A brand: the class's own field, or, for a library class,
               instanceof. *)
            let c = js_string (String.sub k 3 (String.length k - 3)) in
            Printf.sprintf "(%s === __tok(%s) || (typeof globalThis[%s] === \"function\" && %s instanceof globalThis[%s]))"
              (access s f.key) c c s c
        | _ -> "(" ^ key_js f.key ^ " in " ^ s ^ " && " ^ test (access s f.key) f.ty ^ ")"
      in
      (* A closed row's keys are its user keys, brands among them; __keys
         counts the same, and leaves out the tag. *)
      let closed = if kind = Row.Closed then [ "__keys(" ^ s ^ ") === " ^ string_of_int (List.length fields) ] else [] in
      let obj = String.concat " && " ((is_object s :: List.map field fields) @ closed) in
      (* null and undefined are the bare rows of their tokens (decision D2). *)
      if fields = [] then "(" ^ s ^ " == null || " ^ obj ^ ")" else "(" ^ obj ^ ")"
  | Arrow _ -> "typeof " ^ s ^ " === \"function\""
  | And (a, b) -> "(" ^ test s a ^ " && " ^ test s b ^ ")"
  | Or (a, b) -> "(" ^ test s a ^ " || " ^ test s b ^ ")"
  | Not a -> "!(" ^ test s a ^ ")"
  | Pred (n, _) -> pred_test n ^ "(" ^ s ^ ")"

(* --- instrumented checks ------------------------------------------------------

   In the instrumented mode (goal 2, step 4), the program checks as it runs
   that each let binder, parameter, and result is in the type the checker
   gave it. Part of a type no test can decide is checked by what must hold if
   the type is right: a mut field's contents are in its type (the store
   invariant), an array's or dictionary's elements in its element type, and a
   function is a function; a type variable is not checked, and a complement
   only when its type is decided exactly. So a failed check is a real
   violation: of the checker, the translation, or a trusted primitive. *)

(* The program's preds, for unfolding a pred in a check. *)
let instr_preds : (string, string list * ty) Hashtbl.t = Hashtbl.create 8

(* One check function per pred instance, and its body, to print. *)
let checkers : (string * ty list, string) Hashtbl.t = Hashtbl.create 8
let checker_bodies : (string * string) list ref = ref []
let fresh_n = ref 0

let fresh_var () =
  incr fresh_n;
  "__x" ^ string_of_int !fresh_n

(* Whether [test] decides t exactly, so its complement may be tested. *)
let rec exact t =
  match t with
  | Top | Bot | Base _ | Lit _ | Token _ -> true
  | Row { fields; _ } -> List.for_all (fun (f : field) -> f.mode = Imm && (not (CoreSub.phantom f.key)) && exact f.ty) fields
  | And (a, b) | Or (a, b) -> exact a && exact b
  | Not a -> exact a
  | Arrow _ | Forall _ | TVar _ | Pred _ -> false

let is_brand = function Row.Name k -> String.length k > 3 && String.sub k 0 3 = "is%" | _ -> false

let rec deep s t =
  match t with
  | Top | TVar _ -> "true"
  | Arrow _ | Forall _ -> "typeof " ^ s ^ " === \"function\""
  | Bot | Base _ | Lit _ | Token _ -> test s t
  | Row { kind; fields } ->
      let real = List.filter (fun (f : field) -> not (CoreSub.phantom f.key)) fields in
      let field (f : field) =
        if is_brand f.key then test s (Row { kind = Row.Open; fields = [ f ] })
        else if CoreSub.phantom f.key then
          if f.key = Row.Name "%elem" then
            let e = fresh_var () in
            "__elems(" ^ s ^ ", (" ^ e ^ ") => " ^ deep e f.ty ^ ")"
          else "true"
        (* A missing key reads as undefined. A row the core builds has every
           field (D5), but one built outside it, by original code or a
           caller, may leave out an optional field. Reads of it are still
           well typed, and what relies on a field being there is a run-time
           test, which checks that itself. *)
        else "(" ^ key_js f.key ^ " in " ^ s ^ " ? " ^ deep (access s f.key) f.ty ^ " : " ^ deep "undefined" f.ty ^ ")"
      in
      let closed = if kind = Row.Closed then [ "__keys(" ^ s ^ ") === " ^ string_of_int (List.length real) ] else [] in
      let obj = String.concat " && " ((is_object s :: List.map field fields) @ closed) in
      if real = [] then "(" ^ s ^ " == null || " ^ obj ^ ")" else "(" ^ obj ^ ")"
  | And (a, b) -> "(" ^ deep s a ^ " && " ^ deep s b ^ ")"
  | Or (a, b) -> "(" ^ deep s a ^ " || " ^ deep s b ^ ")"
  | Not a -> if exact a then "!(" ^ test s a ^ ")" else "true"
  | Pred (n, args) -> (
      match Hashtbl.find_opt checkers (n, args) with
      | Some f -> f ^ "(" ^ s ^ ")"
      | None -> (
          match Hashtbl.find_opt instr_preds n with
          | None -> "true"
          | Some (params, body) ->
              let f = "__chk" ^ string_of_int (Hashtbl.length checkers) in
              Hashtbl.replace checkers (n, args) f;
              let body = CoreSub.subst (List.combine params args) body in
              (* A value reached again is assumed in the type: a cyclic
                 structure is checked once around. *)
              let code =
                "function " ^ f ^ "(v) {\n  if (typeof v === \"object\" && v !== null) { if (__seen.has(v)) return true; __seen.add(v); }\n  return "
                ^ deep "v" body ^ ";\n}\n"
              in
              checker_bodies := (f, code) :: !checker_bodies;
              f ^ "(" ^ s ^ ")"))

(* The instrumented mode's runtime, shared through globalThis as the main
   runtime is. *)
let instrument_prelude =
  {|// --- instrumented checks ---
const { InstrumentError, __seen, __show, __check, __elems } = globalThis.__tshl_instrument ??= (() => {
  class InstrumentError extends Error { constructor(m) { super(m); this.name = "InstrumentError"; } }
  const __seen = new Set();
  function __show(v) {
    try { const s = JSON.stringify(v); return s === undefined ? String(v) : s; } catch (e) { return String(v); }
  }
  function __check(v, f, what) {
    __seen.clear();
    if (!f(v)) throw new InstrumentError(what + ", but it is " + __show(v));
    return v;
  }
  // Every element of an array, or value of a dictionary.
  function __elems(v, f) {
    if (Array.isArray(v)) return v.every((e) => f(e));
    if (typeof v === "object" && v !== null) return Object.values(v).every((e) => f(e));
    return true;
  }
  return { InstrumentError, __seen, __show, __check, __elems };
})();
|}

(* The state of an instrumented print: the binders' types, by function and
   name (CoreCheck.program_types); the function being printed; and the result
   types of the functions it is inside, innermost first. *)
let instr : (string * string, ty) Hashtbl.t option ref = ref None
let instr_fn = ref ""
let instr_rets : ty list ref = ref []

let check_js v t what = "__check(" ^ v ^ ", (v) => " ^ deep "v" t ^ ", " ^ js_string what ^ ")"

let binder_check x =
  match !instr with
  | None -> ""
  | Some tbl -> (
      match Hashtbl.find_all tbl (!instr_fn, x) with
      | [ t ] -> check_js (mangle x) t (!instr_fn ^ ": " ^ x ^ " should be in " ^ CorePrint.show_ty t) ^ ";\n"
      | _ -> "")

(* --- the runtime ------------------------------------------------------------- *)

(* The runtime: what JavaScript lacks for the core. It is shared through
   globalThis, so every module of a program sees the same tokens and the same
   exception classes, as a brand test and a catch compare identities. *)
let prelude =
  {|"use strict";
// --- runtime: what JavaScript lacks for the core ---
const { CastError, __TE, __TAG, __tok, __row, __keys, __skipped, __default } = globalThis.__tshl_runtime ??= (() => {
  class CastError extends Error { constructor(m) { super(m); this.name = "CastError"; } }
  class __TE { constructor(v) { this.v = v; } }
  const __TAG = "%tag";
  const __tokens = new Map();
  // A token's value, the row with only that token: one object per token, as
  // the brand fields hold, so a brand test compares identities.
  function __tok(name) {
    if (!__tokens.has(name)) __tokens.set(name, Object.freeze(__row(name, [])));
    return __tokens.get(name);
  }
  // A row: its fields, with the token and the brand fields hidden from
  // enumeration, so printing shows what the original object shows.
  function __row(tag, fields) {
    const o = {};
    if (tag !== "") Object.defineProperty(o, __TAG, { value: tag, enumerable: false });
    for (const [k, v] of fields) {
      if (typeof k === "string" && k.startsWith("is%")) Object.defineProperty(o, k, { value: v, enumerable: false });
      else o[k] = v;
    }
    return o;
  }
  // The number of a row's user keys: an array's elements, or an object's own
  // properties, brands included, but not its tag.
  function __keys(v) {
    if (Array.isArray(v)) return v.length;
    return Object.getOwnPropertyNames(v).filter((k) => k !== __TAG).length;
  }
  function __skipped(name) {
    return () => { throw new Error("called " + name + ", which the translation skipped"); };
  }
  // A CommonJS module's default export, as TypeScript's esModuleInterop reads it.
  function __default(m) {
    return m && m.__esModule ? m.default : m;
  }
  return { CastError, __TE, __TAG, __tok, __row, __keys, __skipped, __default };
})();
|}

(* --- terms -------------------------------------------------------------------- *)

(* Where an expression's value goes: returned, assigned to a variable, or
   dropped. *)
type dest = Ret | To of string | Drop

(* --- loops and join points ------------------------------------------------------ *)

(* The core has no loops or statement joins. The front end makes a loop a
   local recursive function that calls itself last, and the code after an if
   or a loop a local function that each branch calls last. JavaScript engines
   do not reuse the caller's frame for a call in tail position, so printed as
   functions, a long loop overflows the stack.

   So in tail position the printer keeps them in the function being printed:
   - a join point, a local function called only in tail position, is a
     labeled block; a call sets its arguments and breaks out, and its body
     follows the block;
   - a loop, a local recursive function called once in tail position and
     calling itself only in tail position, is a labeled while loop; a call
     sets its arguments and continues.
   A loop used any other way is a function whose body is a while loop.

   Each iteration, and each run of a join point's body, binds the parameters
   afresh, so a closure keeps the values it was made with, as it would were
   each one a call. *)

let rec pattern_vars = function
  | PWild | PType _ -> []
  | PVar x | PTyped (x, _) -> [ x ]
  | PFields (_, fs) -> List.concat_map (fun (_, p) -> pattern_vars p) fs

(* Whether f occurs in e, as a use or a binder. *)
let rec occurs_v f = function Var x -> x = f | Lam l -> occurs_lam f l | _ -> false
and occurs_lam f l = List.mem_assoc f l.params || occurs f l.body

and occurs f = function
  | Val v | Read (v, _) | Cast (_, v) | TApp (v, _) | Raise v | RaiseTE v -> occurs_v f v
  | App (g, args) | AppSpread (g, args) -> occurs_v f g || List.exists (occurs_v f) args
  | Let (x, a, b) | Leto (x, a, b) -> x = f || occurs f a || occurs f b
  | LetRec (bs, b) -> List.exists (fun (g, _, l) -> g = f || occurs_lam f l) bs || occurs f b
  | New (_, inits) -> List.exists (fun i -> occurs_v f i.ivalue) inits
  | Write (v, _, w) -> occurs_v f v || occurs_v f w
  | Match (v, arms) -> occurs_v f v || List.exists (fun (p, e) -> List.mem f (pattern_vars p) || occurs f e) arms

(* Whether every use of f in e, printed in tail position, is a call of f with
   n arguments in tail position. A join point's body and an inline loop's
   body are printed in tail position too. *)
let rec tail_only f n e =
  match e with
  | App (Var g, args) when g = f -> List.length args = n && not (List.exists (occurs_v f) args)
  | Let (j, Val (Lam l), m) when j <> f && is_join j l m ->
      (not (List.mem_assoc f l.params)) && tail_only f n l.body && tail_only f n m
  | LetRec _ when inline_loop e <> None -> (
      match inline_loop e with
      | Some (g, l, args) -> g <> f && (not (List.exists (occurs_v f) args)) && (not (List.mem_assoc f l.params)) && tail_only f n l.body
      | None -> false)
  | Let (x, a, b) | Leto (x, a, b) -> x <> f && (not (occurs f a)) && tail_only f n b
  | LetRec (bs, b) -> List.for_all (fun (g, _, l) -> g <> f && not (occurs_lam f l)) bs && tail_only f n b
  | Match (v, arms) ->
      (not (occurs_v f v)) && List.for_all (fun (p, e) -> (not (List.mem f (pattern_vars p))) && tail_only f n e) arms
  | e -> not (occurs f e)

and is_join j l m = (not (occurs_lam j l)) && occurs j m && tail_only j (List.length l.params) m
and is_loop f l = (not (List.mem_assoc f l.params)) && occurs f l.body && tail_only f (List.length l.params) l.body

(* let rec f = ... in f(args), with f a loop. *)
and inline_loop = function
  | LetRec ([ (f, _, l) ], App (Var g, args)) when f = g && (not (List.exists (occurs_v f) args)) && is_loop f l -> Some (f, l, args)
  | _ -> None

(* The loops and join points the code being printed may jump to: for each,
   its label, the variables that carry its arguments, and how to jump. *)
type target = { label : string; vars : string list; jump : string }

let targets : (string * target) list ref = ref []

let target f l jump =
  { label = "__L" ^ mangle f; vars = List.mapi (fun i _ -> "__a" ^ string_of_int i ^ mangle f) l.params; jump }

let rec value = function
  | Var x -> name_js x
  | Num n -> if n < 0. then "(" ^ js_number n ^ ")" else js_number n
  | Str s -> js_string s
  | Bool b -> string_of_bool b
  | Null -> "null"
  | Undefined -> "undefined"
  | Lam l -> lam l

and lam l =
  let n = List.length l.params in
  let params = String.concat ", " (List.mapi (fun i (x, _) -> (if l.rest && i = n - 1 then "..." else "") ^ mangle x) l.params) in
  "((" ^ params ^ ") => {\n" ^ lam_body [] l ^ "})"

(* A loop used other than as inline_loop: a function whose body is a while
   loop. *)
and loop_lam f l =
  let t = target f l "continue" in
  "((" ^ String.concat ", " t.vars ^ ") => {\n" ^ t.label ^ ": while (true) {\n" ^ params_from t l ^ lam_body [ (f, t) ] l ^ "}\n})"

(* A function's body, with its parameters' checks in the instrumented mode.
   [tails] are the targets the body may jump to: only its own loop's. *)
and lam_body tails l =
  let saved = !targets in
  targets := tails;
  let checks = param_checks l in
  if !instr <> None then instr_rets := l.ret :: !instr_rets;
  let body = expr Ret l.body in
  if !instr <> None then instr_rets := List.tl !instr_rets;
  targets := saved;
  checks ^ body

and param_checks l =
  match !instr with
  | None -> ""
  | Some _ ->
      String.concat ""
        (List.map (fun (x, t) -> check_js (mangle x) t (!instr_fn ^ ": parameter " ^ x ^ " should be in " ^ CorePrint.show_ty t) ^ ";\n") l.params)

(* The parameters of a loop iteration or a join point's body, bound afresh
   from the variables that carry the arguments. *)
and params_from t l = String.concat "" (List.map2 (fun (x, _) a -> "const " ^ mangle x ^ " = " ^ a ^ ";\n") l.params t.vars)

(* A tail call of a target: set the next arguments, then jump. The arguments
   name the code's own variables, never the __a ones, so assigning them in
   order is safe. *)
and jump t args = String.concat "" (List.map2 (fun a v -> a ^ " = " ^ value v ^ ";\n") t.vars args) ^ t.jump ^ " " ^ t.label ^ ";\n"

and with_target f t k =
  let saved = !targets in
  targets := (f, t) :: saved;
  let r = k () in
  targets := saved;
  r

and dest_of d v =
  match d with
  | Ret -> (
      match (!instr, !instr_rets) with
      | Some _, t :: _ -> "return " ^ check_js v t (!instr_fn ^ ": the result should be in " ^ CorePrint.show_ty t) ^ ";\n"
      | _ -> "return " ^ v ^ ";\n")
  | To x -> mangle x ^ " = " ^ v ^ ";\n"
  | Drop -> v ^ ";\n"

and expr d e =
  match e with
  | Val v -> dest_of d (value v)
  | App (Var g, args) when d = Ret && List.mem_assoc g !targets -> jump (List.assoc g !targets) args
  | App (f, args) -> dest_of d (value f ^ "(" ^ String.concat ", " (List.map value args) ^ ")")
  | AppSpread (f, args) ->
      let n = List.length args in
      dest_of d (value f ^ "(" ^ String.concat ", " (List.mapi (fun i a -> (if i = n - 1 then "..." else "") ^ value a) args) ^ ")")
  | Let (j, Val (Lam l), m) when d = Ret && is_join j l m ->
      let t = target j l "break" in
      (if t.vars = [] then "" else "let " ^ String.concat ", " t.vars ^ ";\n")
      ^ t.label ^ ": {\n" ^ with_target j t (fun () -> expr Ret m) ^ "}\n" ^ params_from t l ^ param_checks l ^ expr Ret l.body
  | LetRec _ when d = Ret && inline_loop e <> None -> (
      match inline_loop e with
      | Some (f, l, args) ->
          let t = target f l "continue" in
          (if t.vars = [] then "" else "let " ^ String.concat ", " (List.map2 (fun a v -> a ^ " = " ^ value v) t.vars args) ^ ";\n")
          ^ t.label ^ ": while (true) {\n" ^ params_from t l ^ param_checks l ^ with_target f t (fun () -> expr Ret l.body) ^ "}\n"
      | None -> assert false)
  | Let ("_", rhs, body) -> expr Drop rhs ^ expr d body
  | Let (x, rhs, body) -> "let " ^ mangle x ^ ";\n" ^ expr (To x) rhs ^ binder_check x ^ expr d body
  | LetRec ([ (f, _, l) ], body) when is_loop f l -> "const " ^ mangle f ^ " = " ^ loop_lam f l ^ ";\n" ^ expr d body
  | LetRec (binds, body) ->
      String.concat "" (List.map (fun (f, _, l) -> "const " ^ mangle f ^ " = " ^ lam l ^ ";\n") binds) ^ expr d body
  | New (tok, inits) -> dest_of d (row tok inits)
  | Read (v, k) -> dest_of d (access (value v) k)
  | Write (v, k, w) -> access (value v) k ^ " = " ^ value w ^ ";\n" ^ dest_of d "undefined"
  | Match (v, arms) -> match_ d v arms
  | Cast (t, v) ->
      let s = value v in
      "if (!(" ^ test s t ^ ")) throw new CastError(" ^ js_string ("cast to " ^ CorePrint.show_ty t ^ " failed") ^ ");\n"
      ^ dest_of d s
  | TApp (v, _) -> dest_of d (value v)
  | Raise v -> "throw " ^ value v ^ ";\n"
  | RaiseTE v -> "throw new __TE(" ^ value v ^ ");\n"
  | Leto (x, rhs, body) ->
      let x' = mangle x in
      "let " ^ x' ^ ";\ntry {\n" ^ expr (To x) rhs ^ "} catch (__e) {\n" ^ x'
      ^ " = __e instanceof __TE ? __row(\"TE\", [[0, __e.v]]) : __row(\"UE\", [[0, __e]]);\n}\n" ^ binder_check x ^ expr d body

(* A tuple, a row tagged Array with only positional keys, is an array. *)
and row tok inits =
  let positional = List.for_all (fun i -> match i.ikey with Row.Pos _ -> true | _ -> false) inits in
  if tok = Row.Tok "Array" && positional then
    let sorted = List.sort (fun a b -> compare a.ikey b.ikey) inits in
    "[" ^ String.concat ", " (List.map (fun i -> value i.ivalue) sorted) ^ "]"
  else if inits = [] && tok <> Row.Anon then
    (* A token's own row, as a brand holds: the one shared value. *)
    match tok with Row.Tok c -> "__tok(" ^ js_string c ^ ")" | Row.Anon -> assert false
  else
    let tag = match tok with Row.Anon -> "\"\"" | Row.Tok c -> js_string c in
    let field i = "[" ^ key_js i.ikey ^ ", " ^ value i.ivalue ^ "]" in
    "__row(" ^ tag ^ ", [" ^ String.concat ", " (List.map field inits) ^ "])"

(* A pattern as a test on [s] and the bindings it makes. *)
and pattern s = function
  | PWild -> ("true", [])
  | PVar x -> ("true", [ (x, s) ])
  | PType t -> (test s t, [])
  | PTyped (x, t) -> (test s t, [ (x, s) ])
  | PFields (tok, fs) ->
      let head =
        match tok with
        | None -> test s (Row { kind = Row.Open; fields = [] })
        | Some t -> test s (Token t)
      in
      List.fold_left
        (fun (test, binds) (k, p) ->
          let sub = access s k in
          let t, b = pattern sub p in
          (* in works for an array's index and an object's key alike. *)
          let present = key_js k ^ " in " ^ s in
          (test ^ " && " ^ present ^ " && " ^ t, binds @ b))
        (head, []) fs

and match_ d v arms =
  let s = value v in
  let arm (i, (p, body)) =
    let test, binds = pattern s p in
    let bind (x, e) = "const " ^ mangle x ^ " = " ^ e ^ ";\n" in
    (if i = 0 then "if (" else "} else if (") ^ test ^ ") {\n" ^ String.concat "" (List.map bind binds) ^ expr d body
  in
  String.concat "" (List.map arm (List.mapi (fun i a -> (i, a)) arms))
  ^ "} else {\nthrow new Error(\"no arm matched\");\n}\n"


(* --- programs ----------------------------------------------------------------- *)

(* A primitive the JavaScript backend has no implementation of. *)
exception No_impl of string

(* Every name a declaration's code mentions, bound there or not. *)
let rec names_value acc = function Var x -> x :: acc | Lam l -> names_expr acc l.body | _ -> acc

and names_expr acc = function
  | Val v | Read (v, _) | Cast (_, v) | TApp (v, _) | Raise v | RaiseTE v -> names_value acc v
  | App (f, args) | AppSpread (f, args) -> List.fold_left names_value (names_value acc f) args
  | Let (_, a, b) | Leto (_, a, b) -> names_expr (names_expr acc a) b
  | LetRec (bs, b) -> names_expr (List.fold_left (fun acc (_, _, l) -> names_expr acc l.body) acc bs) b
  | New (_, inits) -> List.fold_left (fun acc i -> names_value acc i.ivalue) acc inits
  | Write (v, _, w) -> names_value (names_value acc v) w
  | Match (v, arms) -> List.fold_left (fun acc (_, e) -> names_expr acc e) (names_value acc v) arms

let decl_names = function
  | Fun { lam = l; _ } -> names_expr [] l.body
  | Skipped { original = Some o; _ } -> List.filter_map (function Core_name n -> Some n | _ -> None) o.refs
  | _ -> []

(* --- modules outside the program ------------------------------------------------- *)

(* The module being printed's names for the modules outside the program it
   uses, such as npm packages, and its format. *)
let externals : (string, string) Hashtbl.t = Hashtbl.create 8
let format = ref Script

let external_js modul path =
  let alias = Hashtbl.find externals modul in
  let base, rest =
    match path with
    | "default" :: rest when !format <> Esm -> ("__default(" ^ alias ^ ")", rest)
    | _ -> (alias, path)
  in
  List.fold_left (fun acc k -> acc ^ "[" ^ js_string k ^ "]") base rest

(* A member of a module outside the program is read as tsc reads it, (0,
   m.f), so calling it passes no this. *)
let brand cls = Row { kind = Row.Open; fields = [ { key = Row.Name ("is%" ^ cls); mode = Imm; ty = Token (Row.Tok cls) } ] }

let ref_js = function
  | Core_name n -> name_js n
  | External { modul; path = [] } -> external_js modul []
  | External { modul; path } -> "(0, " ^ external_js modul path ^ ")"
  | Token_of c -> "__tok(" ^ js_string c ^ ")"
  | Brand_test c -> "((v) => " ^ test "v" (brand c) ^ ")"

(* A skipped function's original code, with its references filled in. *)
let original_js o =
  let marker = "__tshl_ref_" in
  let n = String.length o.js and m = String.length marker in
  let b = Buffer.create n in
  let i = ref 0 in
  while !i < n do
    if !i + m <= n && String.sub o.js !i m = marker then begin
      let j = ref (!i + m) in
      while !j < n && o.js.[!j] >= '0' && o.js.[!j] <= '9' do incr j done;
      Buffer.add_string b (ref_js (List.nth o.refs (int_of_string (String.sub o.js (!i + m) (!j - !i - m)))));
      i := !j
    end
    else begin
      Buffer.add_char b o.js.[!i];
      incr i
    end
  done;
  let code = Buffer.contents b in
  if o.self then "(__this, ...__args) => (" ^ code ^ ").apply(__this, __args)" else code

(* --- printing a module ---------------------------------------------------------- *)

let reset instrument (all : program) =
  Hashtbl.reset used_preds;
  Hashtbl.reset checkers;
  Hashtbl.reset instr_preds;
  Hashtbl.reset foreign;
  Hashtbl.reset externals;
  checker_bodies := [];
  fresh_n := 0;
  instr := instrument;
  instr_rets := [];
  List.iter (function Pred { name; params; ty } -> Hashtbl.replace instr_preds name (params, ty) | _ -> ()) all

(* The declarations [own] of a module, and the primitives, tests, and checks
   their code uses. [live] are cells an ES module exports, backed by a
   variable the export names, so an importer sees each write. *)
let module_body (all : program) (own : decl list) live =
  let b = Buffer.create 4096 in
  let used = Hashtbl.create 64 in
  List.iter (fun d -> List.iter (fun n -> Hashtbl.replace used n ()) (decl_names d)) own;
  List.iter
    (function
      | Prim { name; host; _ } when Hashtbl.mem used name -> (
          match JsPrims.impl name host with
          | Some body -> Buffer.add_string b ("const " ^ mangle name ^ " = " ^ body ^ ";\n")
          | None -> raise (No_impl name))
      | _ -> ())
    all;
  let printed = Hashtbl.create 64 in
  List.iter
    (fun d ->
      let name = decl_name d in
      if not (Hashtbl.mem printed name) then begin
        Hashtbl.replace printed name ();
        match d with
        | Global { name; _ } when List.mem name live ->
            let v = "__live_" ^ mangle name in
            Buffer.add_string b
              ("let " ^ v ^ ";\nconst " ^ mangle name ^ " = { get contents() { return " ^ v ^ "; }, set contents(x) { " ^ v
             ^ " = x; } };\n")
        | Global { name; _ } -> Buffer.add_string b ("const " ^ mangle name ^ " = { contents: undefined };\n")
        | Fun { name; lam = l; _ } ->
            instr_fn := name;
            Buffer.add_string b ("const " ^ mangle name ^ " = " ^ lam l ^ ";\n")
        | Skipped { name; original = Some o; _ } -> Buffer.add_string b ("const " ^ mangle name ^ " = " ^ original_js o ^ ";\n")
        | Skipped { name; _ } -> Buffer.add_string b ("const " ^ mangle name ^ " = __skipped(" ^ js_string name ^ ");\n")
        | Pred _ | Prim _ | Module _ -> ()
      end)
    own;
  (* The test functions of the preds the module's tests named, and of the
     preds those name in turn. *)
  let emitted = Hashtbl.create 8 in
  let rec emit () =
    let pending = Hashtbl.fold (fun n () acc -> if Hashtbl.mem emitted n then acc else n :: acc) used_preds [] in
    if pending <> [] then begin
      List.iter
        (fun n ->
          Hashtbl.replace emitted n ();
          match List.find_opt (function Pred { name; _ } -> name = n | _ -> false) all with
          | Some (Pred { ty; _ }) -> Buffer.add_string b ("function " ^ pred_test n ^ "(v) { return " ^ test "v" ty ^ "; }\n")
          | _ -> ())
        (List.sort compare pending);
      emit ()
    end
  in
  emit ();
  List.iter (fun (_, code) -> Buffer.add_string b code) (List.rev !checker_bodies);
  checker_bodies := [];
  Buffer.contents b

let is_main name = String.length name > 5 && String.sub name 0 5 = "main%"
let prelude_for instrument = prelude ^ if instrument <> None then instrument_prelude else ""

(* The program as one script, every file's main run in the order tsc gave
   the files: for running a program whole, as the differential runs do. With
   [instrument], the binders' types from CoreCheck.program_types, it checks
   them as it runs. *)
let program ?instrument (p : program) =
  reset instrument p;
  format := Script;
  let own = List.filter (function Module _ | Pred _ | Prim _ -> false | _ -> true) p in
  let externals_used =
    List.sort_uniq compare
      (List.concat_map
         (function Skipped { original = Some o; _ } -> List.filter_map (function External { modul; _ } -> Some modul | _ -> None) o.refs | _ -> [])
         own)
  in
  let head =
    String.concat ""
      (List.mapi
         (fun i m ->
           let alias = "__pkg" ^ string_of_int i in
           Hashtbl.replace externals m alias;
           "const " ^ alias ^ " = require(" ^ js_string m ^ ");\n")
         externals_used)
  in
  let body = module_body p own [] in
  instr := None;
  let mains = List.filter_map (function Fun { name; _ } | Skipped { name; _ } when is_main name -> Some (mangle name ^ "();\n") | _ -> None) own in
  prelude_for instrument ^ head ^ body ^ String.concat "" mains

(* A module's path as another module imports it. *)
let relative ~from ~target =
  let split p = List.filter (fun s -> s <> "" && s <> ".") (String.split_on_char '/' p) in
  let rec strip a b = match (a, b) with x :: a', y :: b' when x = y -> strip a' b' | _ -> (a, b) in
  let a, b = strip (split (Filename.dirname from)) (split target) in
  let ups = List.map (fun _ -> "..") a in
  let path = String.concat "/" (ups @ b) in
  if ups = [] then "./" ^ path else path

(* A wrapper class for an exported class, for code outside the program: new
   runs the class's constructor function, instanceof tests its brand, and
   its static members reach the class's static functions and cells. *)
let class_shim (all : program) ename cls =
  let prefix = cls ^ "%static%" in
  let n = String.length prefix in
  let statics =
    List.filter_map
      (fun d ->
        let name = decl_name d in
        if String.length name > n && String.sub name 0 n = prefix then
          let m = js_string (String.sub name n (String.length name - n)) in
          match d with
          | Fun _ | Skipped _ -> Some ("  static [" ^ m ^ "](...a) { return " ^ name_js name ^ "(...a); }\n")
          | Global _ ->
              Some
                ("  static get [" ^ m ^ "]() { return " ^ name_js name ^ ".contents; }\n  static set [" ^ m ^ "](x) { " ^ name_js name
               ^ ".contents = x; }\n")
          | _ -> None
        else None)
      all
  in
  let has_new = List.exists (fun d -> decl_name d = cls ^ "%new" && match d with Fun _ | Skipped _ -> true | _ -> false) all in
  let ctor =
    if has_new then "  constructor(...a) { return " ^ name_js (cls ^ "%new") ^ "(...a); }\n"
    else "  constructor() { throw new TypeError(" ^ js_string ("cannot construct " ^ ename) ^ "); }\n"
  in
  let base = match String.index_opt cls '%' with Some i -> String.sub cls 0 i | None -> cls in
  "class " ^ base ^ " {\n" ^ ctor ^ "  static [Symbol.hasInstance](v) { return " ^ test "v" (brand cls) ^ "; }\n" ^ String.concat "" statics ^ "}"

let enum_object members =
  let field (k, v) =
    match v with
    | Enum_str s -> [ js_string k ^ ": " ^ js_string s ]
    | Enum_num f -> [ js_string k ^ ": " ^ js_number f; js_string (js_number f) ^ ": " ^ js_string k ]
  in
  "Object.freeze({ " ^ String.concat ", " (List.concat_map field members) ^ " })"

(* Each module of the program as its own file: its path and its code. *)
let modules ?instrument (p : program) =
  let mods = Core.modules p in
  let module_of = Hashtbl.create 64 in
  List.iter
    (function
      | (Global { name; src; _ } | Fun { name; src; _ } | Skipped { name; src; _ }) -> Hashtbl.replace module_of name src.file
      | _ -> ())
    p;
  let by_file = Hashtbl.create 16 in
  List.iter (fun (m : modul) -> Hashtbl.replace by_file m.file m) mods;
  List.map
    (fun (m : modul) ->
      reset instrument p;
      format := m.format;
      let own =
        List.filter
          (function Global { src; _ } | Fun { src; _ } | Skipped { src; _ } -> src.file = m.file | _ -> false)
          p
      in
      (* The program modules it loads: its imports in source order, then any
         other module defining a name its code uses. *)
      let export_refs =
        List.concat_map
          (fun e ->
            match e.what with
            | Is_value (Core_name n) | Is_cell n -> [ n ]
            | Is_class c -> List.filter_map (fun d -> let n = decl_name d in if String.length n > String.length c && String.sub n 0 (String.length c + 1) = c ^ "%" then Some n else None) p
            | _ -> [])
          m.exports
      in
      let used = List.sort_uniq compare (List.concat_map decl_names own @ export_refs) in
      let elsewhere n =
        match Hashtbl.find_opt module_of n with
        | Some f when f <> m.file -> (
            match Hashtbl.find_opt by_file f with Some (other : modul) when other.format <> Script -> Some f | _ -> None)
        | _ -> None
      in
      let needed = List.sort_uniq compare (List.filter_map elsewhere used) in
      let source = List.map (function Of_file f -> `File f | Of_module x -> `Ext x) m.imports in
      let extra_files = List.filter (fun f -> not (List.mem (`File f) source)) needed in
      let ext_refs =
        List.concat_map
          (function Skipped { original = Some o; _ } -> List.filter_map (function External { modul; _ } -> Some modul | _ -> None) o.refs | _ -> [])
          own
        @ List.filter_map (fun e -> match e.what with Is_value (External { modul; _ }) -> Some modul | _ -> None) m.exports
      in
      let extra_ext = List.sort_uniq compare (List.filter (fun x -> not (List.mem (`Ext x) source)) ext_refs) in
      let loads = source @ List.map (fun f -> `File f) extra_files @ List.map (fun x -> `Ext x) extra_ext in
      let file_alias = Hashtbl.create 8 in
      let head =
        String.concat ""
          (List.mapi
             (fun i l ->
               match l with
               | `File f -> (
                   match Hashtbl.find_opt by_file f with
                   | None -> ""
                   | Some (other : modul) ->
                       let alias = "__m" ^ string_of_int i in
                       Hashtbl.replace file_alias f alias;
                       let path = js_string (relative ~from:m.out ~target:other.out) in
                       if other.format = Script then (if m.format = Esm then "import " ^ path ^ ";\n" else "require(" ^ path ^ ");\n")
                       else if m.format = Esm then "import { __tshl as " ^ alias ^ " } from " ^ path ^ ";\n"
                       else "const " ^ alias ^ " = require(" ^ path ^ ").__tshl;\n")
               | `Ext x ->
                   if Hashtbl.mem externals x then ""
                   else
                     let alias = "__pkg" ^ string_of_int i in
                     Hashtbl.replace externals x alias;
                     if m.format = Esm then "import * as " ^ alias ^ " from " ^ js_string x ^ ";\n"
                     else "const " ^ alias ^ " = require(" ^ js_string x ^ ");\n")
             loads)
      in
      List.iter
        (fun n ->
          match elsewhere n with
          | Some f -> ( match Hashtbl.find_opt file_alias f with Some a -> Hashtbl.replace foreign n (a ^ "." ^ mangle n) | None -> ())
          | None -> ())
        used;
      (* What other modules of the program reach: every name it defines. *)
      let links =
        "{ "
        ^ String.concat ", "
            (List.filter_map
               (function
                 | Global { name; _ } | Fun { name; _ } | Skipped { name; _ } ->
                     Some ("get " ^ mangle name ^ "() { return " ^ mangle name ^ "; }")
                 | _ -> None)
               own)
        ^ " }"
      in
      let live = if m.format = Esm then List.filter_map (fun e -> match e.what with Is_cell c when elsewhere c = None -> Some c | _ -> None) m.exports else [] in
      let body = module_body p own live in
      let shims =
        String.concat ""
          (List.map
             (fun e ->
               match e.what with
               | Is_class c -> "const __class_" ^ mangle c ^ " = " ^ class_shim p e.ename c ^ ";\n"
               | Is_enum ms -> "const __enum_" ^ e.ename ^ " = " ^ enum_object ms ^ ";\n"
               | _ -> "")
             m.exports)
      in
      instr := None;
      let export_js e =
        match e.what with
        | Is_value r -> ref_js r
        | Is_cell c -> name_js c ^ ".contents"
        | Is_class c -> "__class_" ^ mangle c
        | Is_enum _ -> "__enum_" ^ e.ename
      in
      let main = match m.main with Some n -> mangle n ^ "();\n" | None -> "" in
      let code =
        match m.format with
        | Script -> prelude_for instrument ^ head ^ body ^ shims ^ main
        | Cjs ->
            let exports =
              String.concat ""
                (List.map
                   (fun e ->
                     "Object.defineProperty(exports, " ^ js_string e.ename ^ ", { enumerable: true, get: () => " ^ export_js e ^ " });\n")
                   m.exports)
            in
            prelude_for instrument ^ "Object.defineProperty(exports, \"__esModule\", { value: true });\n"
            ^ "Object.defineProperty(exports, \"__tshl\", { value: " ^ links ^ " });\n" ^ exports ^ head ^ body ^ shims ^ main
        | Esm ->
            let exports =
              String.concat ""
                (List.mapi
                   (fun i e ->
                     let local =
                       match e.what with
                       | Is_value (Core_name n) when elsewhere n = None -> mangle n
                       | Is_cell c when List.mem c live -> "__live_" ^ mangle c
                       | Is_class c -> "__class_" ^ mangle c
                       | Is_enum _ -> "__enum_" ^ e.ename
                       | _ -> "__export" ^ string_of_int i
                     in
                     let bind = if String.length local > 8 && String.sub local 0 8 = "__export" then "const " ^ local ^ " = " ^ export_js e ^ ";\n" else "" in
                     bind ^ "export { " ^ local ^ " as " ^ e.ename ^ " };\n")
                   m.exports)
            in
            prelude_for instrument ^ "export const __tshl = " ^ links ^ ";\n" ^ head ^ body ^ shims ^ main ^ exports
      in
      (Filename.concat m.root m.out, code))
    mods
