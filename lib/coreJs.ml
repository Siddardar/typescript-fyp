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
        else "(" ^ key_js f.key ^ " in " ^ s ^ " && " ^ deep (access s f.key) f.ty ^ ")"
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

let instrument_prelude =
  {|// --- instrumented checks ---
class InstrumentError extends Error { constructor(m) { super(m); this.name = "InstrumentError"; } }
let __seen = new Set();
function __show(v) {
  try { const s = JSON.stringify(v); return s === undefined ? String(v) : s; } catch (e) { return String(v); }
}
function __check(v, f, what) {
  __seen = new Set();
  if (!f(v)) throw new InstrumentError(what + ", but it is " + __show(v));
  return v;
}
// Every element of an array, or value of a dictionary.
function __elems(v, f) {
  if (Array.isArray(v)) return v.every((e) => f(e));
  if (typeof v === "object" && v !== null) return Object.values(v).every((e) => f(e));
  return true;
}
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

let prelude =
  {|"use strict";
// --- runtime: what JavaScript lacks for the core ---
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
|}

(* --- terms -------------------------------------------------------------------- *)

(* Where an expression's value goes: returned, assigned to a variable, or
   dropped. *)
type dest = Ret | To of string | Drop

let rec value = function
  | Var x -> mangle x
  | Num n -> if n < 0. then "(" ^ js_number n ^ ")" else js_number n
  | Str s -> js_string s
  | Bool b -> string_of_bool b
  | Null -> "null"
  | Undefined -> "undefined"
  | Lam l -> lam l

and lam l =
  let params = String.concat ", " (List.map (fun (x, _) -> mangle x) l.params) in
  match !instr with
  | None -> "((" ^ params ^ ") => {\n" ^ expr Ret l.body ^ "})"
  | Some _ ->
      let checks =
        List.map (fun (x, t) -> check_js (mangle x) t (!instr_fn ^ ": parameter " ^ x ^ " should be in " ^ CorePrint.show_ty t) ^ ";\n") l.params
      in
      instr_rets := l.ret :: !instr_rets;
      let body = expr Ret l.body in
      instr_rets := List.tl !instr_rets;
      "((" ^ params ^ ") => {\n" ^ String.concat "" checks ^ body ^ "})"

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
  | App (f, args) -> dest_of d (value f ^ "(" ^ String.concat ", " (List.map value args) ^ ")")
  | Let ("_", rhs, body) -> expr Drop rhs ^ expr d body
  | Let (x, rhs, body) -> "let " ^ mangle x ^ ";\n" ^ expr (To x) rhs ^ binder_check x ^ expr d body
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

(* The program as JavaScript. With [instrument], the binders' types from
   CoreCheck.program_types, it checks them as it runs. *)
let program ?instrument (p : program) =
  Hashtbl.reset used_preds;
  Hashtbl.reset checkers;
  Hashtbl.reset instr_preds;
  checker_bodies := [];
  fresh_n := 0;
  instr := instrument;
  instr_rets := [];
  List.iter (function Pred { name; params; ty } -> Hashtbl.replace instr_preds name (params, ty) | _ -> ()) p;
  let b = Buffer.create 4096 in
  Buffer.add_string b prelude;
  if instrument <> None then Buffer.add_string b instrument_prelude;
  List.iter
    (function
      | Pred _ -> ()
      | Prim { name; host; _ } -> (
          match JsPrims.impl name host with
          | Some body -> Buffer.add_string b ("const " ^ mangle name ^ " = " ^ body ^ ";\n")
          | None -> raise (No_impl name))
      | Global { name; _ } -> Buffer.add_string b ("const " ^ mangle name ^ " = { contents: undefined };\n")
      | Fun { name; lam = l; _ } ->
          instr_fn := name;
          Buffer.add_string b ("const " ^ mangle name ^ " = " ^ lam l ^ ";\n")
      | Skipped { name; _ } -> Buffer.add_string b ("const " ^ mangle name ^ " = __skipped(" ^ js_string name ^ ");\n"))
    p;
  (* The test functions of the preds the program's tests named, and of the
     preds those name in turn. *)
  let emitted = Hashtbl.create 8 in
  let rec emit () =
    let pending = Hashtbl.fold (fun n () acc -> if Hashtbl.mem emitted n then acc else n :: acc) used_preds [] in
    if pending <> [] then begin
      List.iter
        (fun n ->
          Hashtbl.replace emitted n ();
          match List.find_opt (function Pred { name; _ } -> name = n | _ -> false) p with
          | Some (Pred { ty; _ }) -> Buffer.add_string b ("function " ^ pred_test n ^ "(v) { return " ^ test "v" ty ^ "; }\n")
          | _ -> ())
        (List.sort compare pending);
      emit ()
    end
  in
  emit ();
  List.iter (fun (_, code) -> Buffer.add_string b code) (List.rev !checker_bodies);
  instr := None;
  (* Run each file's main, in the order tsc gave the files. *)
  List.iter
    (function
      | Fun { name; _ } | Skipped { name; _ } when String.length name > 5 && String.sub name 0 5 = "main%" ->
          Buffer.add_string b (mangle name ^ "();\n")
      | _ -> ())
    p;
  Buffer.contents b
