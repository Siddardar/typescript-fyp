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

open JsPrims

(* Names JavaScript reserves, and the globals the printed code itself uses.
   A core name that is one of these is renamed. The printer's own names all
   start with __, so a core name starting with __ is renamed too. *)
let reserved =
  [ "break"; "case"; "catch"; "class"; "const"; "continue"; "debugger"; "default"; "delete"; "do"; "else"; "enum"; "export";
    "extends"; "false"; "finally"; "for"; "function"; "if"; "import"; "in"; "instanceof"; "new"; "null"; "return"; "super";
    "switch"; "this"; "throw"; "true"; "try"; "typeof"; "var"; "void"; "while"; "with"; "yield"; "let"; "static";
    "implements"; "interface"; "package"; "private"; "protected"; "public"; "await"; "arguments"; "eval"; "undefined";
    "NaN"; "Infinity"; "globalThis"; "console"; "String"; "Number"; "Array"; "Object"; "Reflect"; "Symbol"; "Error"; "TypeError";
    "JSON"; "Math"; "require"; "exports"; "module"; "CastError"; "InstrumentError" ]

(* Each core name's JavaScript identifier, and the identifiers given out. *)
let idents : (string, string) Hashtbl.t = Hashtbl.create 256
let taken : (string, unit) Hashtbl.t = Hashtbl.create 256

(* The identifier a core name would like: the name itself when it is one,
   and otherwise the name with a leading % dropped and each character an
   identifier may not hold made _: %t1 is t1, sum%2 sum_2, P%new P_new. *)
let candidate name =
  if name = "this" then "self"
  else
    let b = Buffer.create (String.length name) in
    String.iter
      (fun c ->
        match c with
        | 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '$' -> Buffer.add_char b c
        | '%' when Buffer.length b = 0 -> ()
        | _ -> Buffer.add_char b '_')
      name;
    let s = Buffer.contents b in
    let s = if s = "" then "_" else s in
    let s = match s.[0] with '0' .. '9' -> "_" ^ s | _ -> s in
    let s = if String.length s >= 2 && String.sub s 0 2 = "__" then "$" ^ s else s in
    if List.mem s reserved then s ^ "_" else s

(* A core name as a JavaScript identifier. Different core names get
   different identifiers: a name whose candidate is taken gets the first of
   candidate_1, candidate_2, ... that is free. So no printed name shadows
   another, and none is a name the printer uses for itself. *)
let mangle name =
  match Hashtbl.find_opt idents name with
  | Some s -> s
  | None ->
      let c = candidate name in
      let rec free k =
        let s = if k = 0 then c else c ^ "_" ^ string_of_int k in
        if Hashtbl.mem taken s then free (k + 1) else s
      in
      let s = free 0 in
      Hashtbl.replace idents name s;
      Hashtbl.replace taken s ();
      s

(* How the module being printed reaches names it does not define: each core
   name defined in another module, as an expression. *)
let foreign : (string, string) Hashtbl.t = Hashtbl.create 16

(* The program's primitives, and those the module being printed uses as a
   value, which need their function printed. A call prints inline. *)
let prims : (string, host option) Hashtbl.t = Hashtbl.create 64
let prims_used : (string, unit) Hashtbl.t = Hashtbl.create 64

(* The program's classes, by name, and those code outside the core can
   construct or extend: an exported class, or one original code names. *)
let classes : (string, cls) Hashtbl.t = Hashtbl.create 16
let constructed : (string, unit) Hashtbl.t = Hashtbl.create 16

let name_js x =
  match Hashtbl.find_opt foreign x with
  | Some e -> e
  | None ->
      if Hashtbl.mem prims x then Hashtbl.replace prims_used x ();
      mangle x

(* A path from the global object: Math.max, or globalThis.f where the
   program has a name f of its own. *)
let global_path = function
  | [] -> atom "globalThis"
  | head :: rest ->
      let base = if valid_ident head && not (Hashtbl.mem taken head) then atom head else dot (atom "globalThis") head in
      List.fold_left dot base rest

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

(* A number in its shortest form that reads back as the same number. *)
let js_number f =
  if Float.is_nan f then "NaN"
  else if f = Float.infinity then "Infinity"
  else if f = Float.neg_infinity then "-Infinity"
  else if Float.is_integer f && Float.abs f < 1e21 then Printf.sprintf "%.0f" f
  else
    let rec go p =
      let s = Printf.sprintf "%.*g" p f in
      if p >= 17 || float_of_string s = f then s else go (p + 1)
    in
    go 1

(* --- types, as run-time tests ------------------------------------------------ *)

let key_js = function
  | Row.Registered name -> "Symbol.for(" ^ js_string name ^ ")"
  | Row.Name f | Row.Composite (f, _) -> js_string f
  | Row.Pos i -> string_of_int i

(* A field of [o], a variable or a read from one. *)
let field_of o = function
  | Row.Registered _ as k -> index o (atom (key_js k))
  | Row.Name f | Row.Composite (f, _) -> dot o f
  | Row.Pos i -> index o (atom (string_of_int i))

let access o k = (field_of (atom o) k).s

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
  | Base Number -> "typeof " ^ s ^ " === \"number\""
  | Base String -> "typeof " ^ s ^ " === \"string\""
  | Base Boolean -> "typeof " ^ s ^ " === \"boolean\""
  | Lit (LStr x) -> s ^ " === " ^ js_string x
  | Lit (LNum n) -> s ^ " === " ^ (if n < 0. then "(" ^ js_number n ^ ")" else js_number n)
  | Lit (LBool b) -> s ^ " === " ^ string_of_bool b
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

(* The runtime: what JavaScript lacks for the core. A file gets only the
   pieces its code names, and the pieces those use. They are shared through
   globalThis, so every module of a program sees the same tokens and the
   same exception classes, as a brand test and a catch compare identities:
   the first module to define a piece defines it for all.

   Each piece: its name, the pieces it uses, and its definition. A comment
   at the head of a definition is printed above it. *)
let runtime_parts =
  [
    ("CastError", [], {|class CastError extends Error { constructor(m) { super(m); this.name = "CastError"; } }|});
    ("__TE", [], {|class __TE { constructor(v) { this.v = v; } }|});
    (* A constant: each file holds its own. *)
    ("__TAG", [], {|"%tag"|});
    ( "__row",
      [ "__TAG" ],
      {|// A row: its fields, with the token and the brand fields hidden from
// enumeration, so printing shows what the original object shows.
function __row(tag, fields) {
  const o = {};
  if (tag !== "") Object.defineProperty(o, __TAG, { value: tag, enumerable: false });
  for (const [k, v] of fields) {
    if (typeof k === "string" && k.startsWith("is%")) Object.defineProperty(o, k, { value: v, enumerable: false });
    else o[k] = v;
  }
  return o;
}|} );
    ( "__extend",
      [],
      {|// An instance of a class of the program, o: its fields, then its brands
// and method slots, hidden from enumeration, as JavaScript keeps methods on
// the class and off its instances.
function __extend(o, fields, hidden) {
  Object.assign(o, fields);
  for (const k in hidden) Object.defineProperty(o, k, { value: hidden[k], writable: true, configurable: true });
  return o;
}|} );
    ( "__inst",
      [ "__extend" ],
      {|function __inst(cls, fields, hidden) {
  return __extend(Object.create(cls.prototype), fields, hidden);
}|} );
    ( "__tok",
      [ "__row" ],
      {|// A token's value, the row with only that token: one object per token, as
// the brand fields hold, so a brand test compares identities.
((tokens) => (name) => {
  if (!tokens.has(name)) tokens.set(name, Object.freeze(__row(name, [])));
  return tokens.get(name);
})(new Map())|} );
    ( "__keys",
      [ "__TAG" ],
      {|// The number of a row's user keys: an array's elements, or an object's own
// properties, brands included, but not its tag.
function __keys(v) {
  if (Array.isArray(v)) return v.length;
  return Reflect.ownKeys(v).filter((k) => k !== __TAG).length;
}|} );
    ( "__skipped",
      [],
      {|function __skipped(name) {
  return () => { throw new Error("called " + name + ", which the translation skipped"); };
}|} );
    ( "__default",
      [],
      {|// A CommonJS module's default export, as TypeScript's esModuleInterop reads it.
function __default(m) {
  return m && m.__esModule ? m.default : m;
}|} );
    (* The instrumented mode's. *)
    ("InstrumentError", [], {|class InstrumentError extends Error { constructor(m) { super(m); this.name = "InstrumentError"; } }|});
    ("__seen", [], {|new Set()|});
    ( "__show",
      [],
      {|function __show(v) {
  try { const s = JSON.stringify(v); return s === undefined ? String(v) : s; } catch (e) { return String(v); }
}|} );
    ( "__check",
      [ "__seen"; "__show"; "InstrumentError" ],
      {|function __check(v, f, what) {
  __seen.clear();
  if (!f(v)) throw new InstrumentError(what + ", but it is " + __show(v));
  return v;
}|} );
    ( "__elems",
      [],
      {|// Every element of an array, or value of a dictionary.
function __elems(v, f) {
  if (Array.isArray(v)) return v.every((e) => f(e));
  if (typeof v === "object" && v !== null) return Object.values(v).every((e) => f(e));
  return true;
}|} );
  ]

let ident_char = function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '$' -> true | _ -> false

(* Whether [sub] occurs in [s] at [i]. *)
let at s i sub =
  let m = String.length sub in
  i + m <= String.length s
  &&
  let rec go k = k >= m || (s.[i + k] = sub.[k] && go (k + 1)) in
  go 0

let contains_sub s sub =
  let rec go i = i + String.length sub <= String.length s && (at s i sub || go (i + 1)) in
  go 0

(* Whether [code] names [name], as a whole identifier. *)
let mentions code name =
  let n = String.length code and m = String.length name in
  let rec go i =
    i + m <= n
    && ((at code i name && (i = 0 || not (ident_char code.[i - 1])) && (i + m = n || not (ident_char code.[i + m]))) || go (i + 1))
  in
  go 0

(* The runtime pieces [names] and those they use, in the table's order. *)
let runtime names =
  let rec close acc = function
    | [] -> acc
    | x :: rest ->
        if List.mem x acc then close acc rest
        else
          let uses = match List.find_opt (fun (n, _, _) -> n = x) runtime_parts with Some (_, u, _) -> u | None -> [] in
          close (x :: acc) (uses @ rest)
  in
  let needed = close [] names in
  let parts = List.filter (fun (n, _, _) -> List.mem n needed) runtime_parts in
  let is_comment l = String.length l > 1 && String.sub l 0 2 = "//" in
  let piece (n, _, def) =
    let lines = String.split_on_char '\n' def in
    let comment = String.concat "" (List.map (fun l -> l ^ "\n") (List.filter is_comment lines)) in
    let code = String.concat "\n" (List.filter (fun l -> not (is_comment l)) lines) in
    if n = "__TAG" then comment ^ "const __TAG = " ^ code ^ ";\n" else comment ^ "const " ^ n ^ " = __rt." ^ n ^ " ??= " ^ code ^ ";\n"
  in
  "\"use strict\";\n"
  ^
  if parts = [] then ""
  else
    "// --- runtime: what JavaScript lacks for the core ---\n"
    ^ (if List.exists (fun (n, _, _) -> n <> "__TAG") parts then "const __rt = globalThis.__tshl_runtime ??= {};\n" else "")
    ^ String.concat "" (List.map piece parts)

(* The runtime [code] needs. *)
let runtime_for code = runtime (List.filter_map (fun (n, _, _) -> if mentions code n then Some n else None) runtime_parts)

(* The whole runtime but the instrumented mode's. *)
let prelude = runtime [ "CastError"; "__TE"; "__TAG"; "__row"; "__tok"; "__keys"; "__skipped"; "__default" ]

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

   A parameter is a variable the jumps assign. A loop's parameter that a
   function made inside the loop reads is instead copied into a constant at
   each pass, so the function keeps the value it was made with, as it would
   were each pass a call. A jump that only falls through to where it would
   go is not printed, and a loop whose body is an if that leaves the loop in
   its else tests the condition in its while. *)

let rec pattern_vars = function
  | PWild | PType _ -> []
  | PVar x | PTyped (x, _) -> [ x ]
  | PFields (_, fs) -> List.concat_map (fun (_, p) -> pattern_vars p) fs

(* Whether f occurs in e, as a use or a binder. *)
let rec occurs_v f = function Var x -> x = f | Lam l -> occurs_lam f l | _ -> false
and occurs_lam f l = List.mem_assoc f l.params || occurs f l.body

and occurs f = function
  | Val v | Read (v, _) | Cast (_, v) | TApp (v, _) | Poly (v, _, _) | Raise v | RaiseTE v -> occurs_v f v
  | App (g, args) | AppSpread (g, args) -> occurs_v f g || List.exists (occurs_v f) args
  | Let (x, a, b) | Leto (x, a, b) -> x = f || occurs f a || occurs f b
  | LetRec (bs, b) -> List.exists (fun (g, _, l) -> g = f || occurs_lam f l) bs || occurs f b
  | New (_, inits) -> List.exists (fun i -> occurs_v f i.ivalue) inits
  | NewWith (_, _, args, inits) -> List.exists (occurs_v f) args || List.exists (fun i -> occurs_v f i.ivalue) inits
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
   its label, its parameters with the variables that carry their values (its
   slots), and how to jump. *)
type target = { label : string; slots : (string * string option) list; jump : string }

let targets : (string * target) list ref = ref []

(* --- values used once -------------------------------------------------------------

   The core names every intermediate value: a * b * c is let t1 = a * b in
   let t2 = t1 * c in t2. Printed one variable each, the output is hard to
   read, so the printer puts a value back where it is used:
   - a temporary bound to a variable or a literal is printed as that
     variable or literal;
   - a temporary used once is printed where it is used, when that keeps the
     order of every effect.
   A temporary is a name the front end made, starting with %. A name from the
   source keeps its variable. Neither happens in the instrumented mode, which
   checks each binder by name.

   The order rule. The expressions waiting to be printed where they are used
   (pending) run in the order they were bound. An expression may take in the
   last few of them, in that order, as it evaluates them left to right; the
   ones before those are printed first, as constants. A statement prints
   every waiting expression first. *)

(* For the top-level function being printed: how many times each name is
   bound and used, and the names used inside a function other than the one
   binding them (a join point or a loop counts as a function). *)
let binds : (string, int) Hashtbl.t = Hashtbl.create 64
let uses : (string, int) Hashtbl.t = Hashtbl.create 64
let crossing : (string, unit) Hashtbl.t = Hashtbl.create 64

let count t x = Option.value ~default:0 (Hashtbl.find_opt t x)

let count_uses (l : lam) =
  Hashtbl.reset binds;
  Hashtbl.reset uses;
  Hashtbl.reset crossing;
  let scope = Hashtbl.create 64 and next = ref 0 in
  let bump t x = Hashtbl.replace t x (count t x + 1) in
  let bind k x =
    bump binds x;
    Hashtbl.replace scope x k
  in
  let rec v k = function
    | Var x -> (
        bump uses x;
        match Hashtbl.find_opt scope x with Some k' when k' <> k -> Hashtbl.replace crossing x () | _ -> ())
    | Lam l -> lam l
    | _ -> ()
  and lam l =
    incr next;
    let k = !next in
    List.iter (fun (x, _) -> bind k x) l.params;
    e k l.body
  and e k = function
    | Val x | Read (x, _) | Cast (_, x) | TApp (x, _) | Poly (x, _, _) | Raise x | RaiseTE x -> v k x
    | App (f, args) | AppSpread (f, args) ->
        v k f;
        List.iter (v k) args
    | Let (x, a, b) | Leto (x, a, b) ->
        e k a;
        bind k x;
        e k b
    | LetRec (bs, b) ->
        List.iter (fun (f, _, _) -> bind k f) bs;
        List.iter (fun (_, _, l) -> lam l) bs;
        e k b
    | New (_, inits) -> List.iter (fun i -> v k i.ivalue) inits
    | NewWith (_, _, args, inits) ->
        List.iter (v k) args;
        List.iter (fun i -> v k i.ivalue) inits
    | Write (x, _, w) ->
        v k x;
        v k w
    | Match (x, arms) ->
        v k x;
        List.iter
          (fun (p, b) ->
            List.iter (bind k) (pattern_vars p);
            e k b)
          arms
  in
  lam l

(* Temporaries printed as the variable or literal they stand for. *)
let aliases : (string, value) Hashtbl.t = Hashtbl.create 64

let rec resolve = function
  | Var x as v -> ( match Hashtbl.find_opt aliases x with Some v' -> resolve v' | None -> v)
  | v -> v

(* Expressions waiting to be printed where they are used, oldest first, each
   with its core expression. *)
let pending : (string * jx * expr) list ref = ref []

let waiting x = List.exists (fun (y, _, _) -> y = x) !pending

let flush () =
  let s = String.concat "" (List.map (fun (x, j, _) -> "const " ^ mangle x ^ " = " ^ j.s ^ ";\n") !pending) in
  pending := [];
  s

(* A temporary bound once and used only in the function binding it. *)
let single x = !instr = None && String.length x > 0 && x.[0] = '%' && count binds x = 1 && not (Hashtbl.mem crossing x)

(* What a temporary may stand for: a literal, or a variable bound at most
   once, so that no other binding of its name comes between. *)
let alias_target v = match resolve v with Var y -> count binds y <= 1 && not (waiting y) | Lam _ -> false | _ -> true

(* --- one variable for a source variable ----------------------------------------

   The core binds a new name each time the source assigns a variable. In

     let s = 0; for (...) s = s + x;

   s is 0, the loop's parameter s%2 is s on each pass, s%3 is s%2 + x and is
   passed to the next pass, and the code after the loop gets the last one as
   s%1. Printed one constant each, every pass copies them. So the printer
   gives such names one variable, assigned where each is bound: the loop
   prints as s = s + x.

   The names merged: a loop's or a join point's parameter and a variable
   passed to it, then names from one source variable, when each is bound
   once, in the function being printed, and used by no function inside it. Two groups of names merge only when no name
   of one is live where a name of the other is bound, so no assignment
   overwrites a value still needed. The first name of a group in the printed
   code declares the variable, with let, and its block holds the others. *)

module S = Set.Make (String)

(* A name's binder: the function and block it is declared in (the block
   innermost first), its place in the printed code, whether it may merge,
   and the names live just after it. *)
type binder = { fn : int; seq : int; block : int list; mergeable : bool; mutable after : S.t }

let binders : (string, binder) Hashtbl.t = Hashtbl.create 64

(* Names used inside a function other than the one binding them. *)
let captured : (string, unit) Hashtbl.t = Hashtbl.create 64

(* The name declaring each merged group, and the other names of the groups,
   which assign its variable. *)
let owners : (string, unit) Hashtbl.t = Hashtbl.create 16
let merged : (string, unit) Hashtbl.t = Hashtbl.create 16

(* How a merged name is declared, where a name gets a const. *)
let decl x = if Hashtbl.mem merged x then "" else if Hashtbl.mem owners x then "let " else "const "

(* Plan the variables of a top-level function. Returns how to restore the
   identifiers it changes. *)
let plan (top : lam) =
  Hashtbl.reset binders;
  Hashtbl.reset captured;
  Hashtbl.reset owners;
  Hashtbl.reset merged;
  (* A temporary printed as the variable it stands for is live where that
     variable is: each use of it counts as a use of the variable. *)
  let stands_for = Hashtbl.create 16 in
  let rec real x = match Hashtbl.find_opt stands_for x with Some y -> real y | None -> x in
  let seq = ref 0 and fns = ref 0 and blocks = ref 0 in
  let pairs = ref [] and funs = ref [] and built = Hashtbl.create 16 in
  let new_block b =
    incr blocks;
    !blocks :: b
  in
  let bind fn block ok x =
    incr seq;
    if not (Hashtbl.mem binders x) then
      let mergeable = ok && String.length x > 0 && x.[0] <> '%' && count binds x = 1 in
      Hashtbl.replace binders x { fn; seq = !seq; block; mergeable; after = S.empty }
  in
  let use fn x = match Hashtbl.find_opt binders x with Some b when b.fn <> fn -> Hashtbl.replace captured x () | _ -> () in
  let pair ps args =
    if List.length ps = List.length args then List.iter2 (fun p a -> match a with Var x -> pairs := (p, x) :: !pairs | _ -> ()) ps args
  in
  (* First the binders, in printed order, and the pairs a call passes. *)
  let rec value fn = function Var x -> use fn x | Lam l -> func None l | _ -> ()
  and func self l =
    incr fns;
    let fn = !fns and block = new_block [] in
    funs := (self, l) :: !funs;
    List.iter (fun (x, _) -> bind fn block true x) l.params;
    walk fn block (match self with Some f -> [ (f, List.map fst l.params) ] | None -> []) true l.body
  and walk fn block tg tail e =
    match e with
    | App (Var g, args) when tail && List.mem_assoc g tg ->
        List.iter (value fn) args;
        pair (List.assoc g tg) args
    | Let (j, Val (Lam l), m) when tail && is_join j l m ->
        let ps = List.map fst l.params in
        List.iter (bind fn block true) ps;
        walk fn (new_block block) ((j, ps) :: tg) true m;
        walk fn block tg true l.body
    | LetRec ([ (f, _, l) ], App (_, args)) when tail && inline_loop e <> None ->
        List.iter (value fn) args;
        let ps = List.map fst l.params in
        pair ps args;
        List.iter (bind fn block true) ps;
        walk fn (new_block block) ((f, ps) :: tg) true l.body
    | Let (x, a, b) | Leto (x, a, b) ->
        (match a with
        | Val (Var y) | TApp (Var y, _) | Poly (Var y, _, _) | Cast (_, Var y) when String.length x > 0 && x.[0] = '%' -> Hashtbl.replace stands_for x y
        | New _ | NewWith _ -> Hashtbl.replace built x ()
        | _ -> ());
        walk fn block tg false a;
        if x <> "_" then bind fn block tail x;
        walk fn block tg tail b
    | LetRec (bs, b) ->
        List.iter (fun (f, _, _) -> bind fn block false f) bs;
        List.iter (fun (f, _, l) -> func (match bs with [ _ ] when is_loop f l -> Some f | _ -> None) l) bs;
        walk fn block tg tail b
    | Match (v, arms) ->
        value fn v;
        List.iter
          (fun (p, body) ->
            let blk = new_block block in
            List.iter (bind fn blk tail) (pattern_vars p);
            walk fn blk tg tail body)
          arms
    | Val v | Read (v, _) | Cast (_, v) | TApp (v, _) | Poly (v, _, _) | Raise v | RaiseTE v -> value fn v
    | App (f, args) | AppSpread (f, args) ->
        value fn f;
        List.iter (value fn) args
    | New (_, inits) -> List.iter (fun i -> value fn i.ivalue) inits
    | NewWith (_, _, args, inits) ->
        List.iter (value fn) args;
        List.iter (fun i -> value fn i.ivalue) inits
    | Write (v, _, w) ->
        value fn v;
        value fn w
  in
  func None top;
  (* Then what is live after each binder. A function's code reads every
     name in it when it is made. *)
  let after x s = match Hashtbl.find_opt binders x with Some b -> b.after <- S.remove x s | None -> () in
  let rec names_v acc = function Var x -> S.add (real x) acc | Lam l -> names_e acc l.body | _ -> acc
  and names_e acc = function
    | Val v | Read (v, _) | Cast (_, v) | TApp (v, _) | Poly (v, _, _) | Raise v | RaiseTE v -> names_v acc v
    | App (f, args) | AppSpread (f, args) -> List.fold_left names_v (names_v acc f) args
    | Let (_, a, b) | Leto (_, a, b) -> names_e (names_e acc a) b
    | LetRec (bs, b) -> names_e (List.fold_left (fun acc (_, _, l) -> names_e acc l.body) acc bs) b
    | New (_, inits) -> List.fold_left (fun acc i -> names_v acc i.ivalue) acc inits
    | NewWith (_, _, args, inits) -> List.fold_left (fun acc i -> names_v acc i.ivalue) (List.fold_left names_v acc args) inits
    | Write (v, _, w) -> names_v (names_v acc v) w
    | Match (v, arms) -> List.fold_left (fun acc (_, e) -> names_e acc e) (names_v acc v) arms
  in
  let params (l : lam) = S.of_list (List.map fst l.params) in
  (* Live before [e], in tail position; [k] gives what is live on entering
     each loop and join point, other than its parameters. *)
  let rec live k e =
    match e with
    | App (Var g, args) when List.mem_assoc g k -> List.fold_left names_v (List.assoc g k) args
    | Let (j, Val (Lam l), m) when is_join j l m ->
        let lb = live k l.body in
        List.iter (fun (x, _) -> after x lb) l.params;
        live ((j, S.diff lb (params l)) :: k) m
    | LetRec ([ (f, _, l) ], App (_, args)) when inline_loop e <> None ->
        let lb = loop k f l in
        List.fold_left names_v (S.diff lb (params l)) args
    | Let ("_", a, b) -> names_e (live k b) a
    | Let (x, a, b) | Leto (x, a, b) ->
        let lb = live k b in
        after x lb;
        names_e (S.remove x lb) a
    | LetRec (bs, b) -> List.fold_left (fun acc (_, _, l) -> names_e acc l.body) (live k b) bs
    | Match (v, arms) ->
        List.fold_left
          (fun acc (p, body) ->
            let la = live k body in
            let xs = pattern_vars p in
            List.iter (fun x -> after x la) xs;
            S.union acc (S.diff la (S.of_list xs)))
          (names_v S.empty v) arms
    | e -> names_e S.empty e
  and loop k f l =
    let ps = params l in
    let rec fix entry =
      let lb = live ((f, entry) :: k) l.body in
      let entry' = S.diff lb ps in
      if S.equal entry' entry then lb else fix entry'
    in
    let lb = fix S.empty in
    List.iter (fun (x, _) -> after x lb) l.params;
    lb
  in
  List.iter
    (fun (self, l) ->
      let lb = match self with Some f -> loop [] f l | None -> live [] l.body in
      List.iter (fun (x, _) -> after x lb) l.params)
    !funs;
  (* Names from one source variable, s, s%2, s%3, merge too where they can,
     after the names a call passes; but not an object built for one, such
     as the cell of a variable a closure reads, which is a new value. *)
  let base x = match String.index_opt x '%' with Some i -> String.sub x 0 i | None -> x in
  let by_base = Hashtbl.create 16 in
  Hashtbl.iter (fun x bx -> if bx.mergeable && not (Hashtbl.mem built x) then Hashtbl.replace by_base (base x) ((bx.seq, x) :: Option.value ~default:[] (Hashtbl.find_opt by_base (base x)))) binders;
  let same_source =
    Hashtbl.fold
      (fun _ xs acc ->
        match List.sort compare xs with (_, x) :: rest -> List.map (fun (_, y) -> (x, y)) rest @ acc | [] -> acc)
      by_base []
  in
  (* Then merge, pair by pair, in printed order. *)
  let b x = Hashtbl.find binders x in
  let ok x =
    match Hashtbl.find_opt binders x with
    | Some bx -> bx.mergeable && count uses x > 0 && not (Hashtbl.mem captured x)
    | None -> false
  in
  let parent = Hashtbl.create 16 and members = Hashtbl.create 16 in
  let rec find x = match Hashtbl.find_opt parent x with Some y -> find y | None -> x in
  let group x = Option.value ~default:[ x ] (Hashtbl.find_opt members (find x)) in
  let interfere x y = S.mem x (b y).after || S.mem y (b x).after in
  let rec encloses outer block = outer = block || match block with _ :: up -> encloses outer up | [] -> false in
  let first xs = List.fold_left (fun o x -> if (b x).seq < (b o).seq then x else o) (List.hd xs) xs in
  List.iter
    (fun (p, x) ->
      if ok p && ok x && (b p).fn = (b x).fn && find p <> find x then begin
        let gp = group p and gx = group x in
        let all = gp @ gx in
        let o = first all in
        if (not (List.exists (fun y -> List.exists (interfere y) gx) gp)) && List.for_all (fun y -> encloses (b o).block (b y).block) all
        then begin
          Hashtbl.replace parent (find x) (find p);
          Hashtbl.replace members (find p) all
        end
      end)
    (List.rev !pairs @ List.sort compare same_source);
  (* Each group's variable takes the shortest of its names. *)
  let saved = ref [] in
  Hashtbl.iter
    (fun root all ->
      if find root = root then begin
        let o = first all in
        Hashtbl.replace owners o ();
        let shortest = List.fold_left (fun a y -> if String.length (mangle y) < String.length (mangle a) then y else a) o all in
        let v = mangle shortest in
        List.iter
          (fun y ->
            if y <> o then Hashtbl.replace merged y ();
            saved := (y, Hashtbl.find_opt idents y) :: !saved)
          all;
        List.iter (fun y -> Hashtbl.replace idents y v) all
      end)
    members;
  fun () -> List.iter (fun (y, s) -> match s with Some s -> Hashtbl.replace idents y s | None -> Hashtbl.remove idents y) !saved

(* A target for loop or join point f. Each parameter's variable: none when
   nothing reads it; the parameter's own when it is bound once and, for a
   loop, no function inside reads it, so one variable serves every pass;
   and otherwise one the printer makes, copied into a constant for the
   parameter at each pass, so a closure keeps the value it was made with.
   A loop that is a function ([`Fn]) takes them as its parameters. *)
let target kind f l jump =
  let x = mangle f in
  let carrier i (p, _) =
    if kind <> `Fn && !instr = None && count uses p = 0 then None
    else if count binds p = 1 && (kind = `Join || not (Hashtbl.mem captured p)) then Some (mangle p)
    else Some ("__" ^ x ^ "_" ^ string_of_int i)
  in
  { label = x; slots = List.mapi (fun i p -> (fst p, carrier i p)) l.params; jump }

(* The last if printed with nothing before it: its text, condition, and
   branches, and its else branch's core and, when it may move after a loop,
   its code there. A loop whose body is this if may test the condition in
   its while. *)
let last_if : (string * string * string * string * expr * string option) option ref = ref None

(* At the start of a loop's body: the loop, and what a jump falls through to
   after the loop. The first if printed takes it. *)
let loop_top : (string * string list * string option) option ref = ref None

(* The targets a jump to which only falls through to where it would go:
   the loop whose body, or the join point whose block, ends here. Such a
   jump prints as nothing. And the loop a plain continue continues. *)
let ends : string list ref = ref []
let innermost : string option ref = ref None

let scoped e i k =
  let se = !ends and si = !innermost and st = !loop_top in
  ends := e;
  innermost := i;
  loop_top := None;
  let r = k () in
  ends := se;
  innermost := si;
  loop_top := st;
  r

(* A counter for the temporaries of a jump whose arguments read a variable it
   sets. *)
let next_n = ref 0

(* [s] without its last line, if that line is [line]. *)
let drop_last line s =
  let n = String.length s and m = String.length line in
  if n >= m && String.sub s (n - m) m = line && (n = m || s.[n - m - 1] = '\n') then String.sub s 0 (n - m) else s

(* Whether every name [e] binds is bound once in the function, so its block
   may be printed without braces. *)
let rec bound_once e =
  let once x = x = "_" || count binds x <= 1 in
  let v = function Lam l -> List.for_all (fun (x, _) -> once x) l.params && bound_once l.body | _ -> true in
  match e with
  | Val x | Read (x, _) | Cast (_, x) | TApp (x, _) | Poly (x, _, _) | Raise x | RaiseTE x -> v x
  | App (f, args) | AppSpread (f, args) -> v f && List.for_all v args
  | Let (x, a, b) | Leto (x, a, b) -> once x && bound_once a && bound_once b
  | LetRec (bs, b) -> List.for_all (fun (f, _, l) -> once f && v (Lam l)) bs && bound_once b
  | New (_, inits) -> List.for_all (fun i -> v i.ivalue) inits
  | NewWith (_, _, args, inits) -> List.for_all v args && List.for_all (fun i -> v i.ivalue) inits
  | Write (x, _, w) -> v x && v w
  | Match (x, arms) -> v x && List.for_all (fun (p, b) -> List.for_all once (pattern_vars p) && bound_once b) arms

let is_tuple tok inits = tok = Row.Tok "Array" && List.for_all (fun i -> match i.ikey with Row.Pos _ -> true | _ -> false) inits
let row_order tok inits = if is_tuple tok inits then List.sort (fun a b -> compare a.ikey b.ikey) inits else inits

(* The variables an expression evaluates, in the order its JavaScript
   evaluates them. *)
let evars e =
  let v x = match resolve x with Var y -> [ y ] | _ -> [] in
  match e with
  | Val x | TApp (x, _) | Poly (x, _, _) | Read (x, _) | Raise x | RaiseTE x | Cast (_, x) -> v x
  | App (f, args) | AppSpread (f, args) -> v f @ List.concat_map v args
  | New (tok, inits) -> List.concat_map (fun i -> v i.ivalue) (row_order tok inits)
  | NewWith (_, _, args, inits) -> List.concat_map v args @ List.concat_map (fun i -> v i.ivalue) inits
  | Write (x, _, w) -> v x @ v w
  | _ -> []

(* Print with [render] an expression evaluating [vars], under the order rule:
   the statements to print before it, and what [render] gives. With [keep],
   the waiting expressions it does not take in stay waiting; otherwise they
   are printed first. *)
let render_with ~keep vars render =
  let names = List.map (fun (x, _, _) -> x) !pending in
  let used = List.filter (fun x -> List.mem x names) vars in
  let m = List.length names and n = List.length used in
  let last = List.filteri (fun i _ -> i >= m - n) !pending in
  if List.map (fun (x, _, _) -> x) last = used then begin
    let before = List.filteri (fun i _ -> i < m - n) !pending in
    pending := last;
    let r = render () in
    pending := before;
    ((if keep then "" else flush ()), r)
  end
  else
    let pre = flush () in
    (pre, render ())

(* A row field's name in an object literal. *)
let prop_key = function
  | Row.Registered _ as k -> "[" ^ key_js k ^ "]"
  | Row.Name f | Row.Composite (f, _) -> if valid_ident f then f else js_string f
  | Row.Pos i -> string_of_int i

(* A function body that only returns, as an arrow's expression body. *)
let concise body =
  let n = String.length body in
  if n > 9 && String.sub body 0 7 = "return " && String.index body '\n' = n - 1 && body.[n - 2] = ';' then
    let e = String.sub body 7 (n - 9) in
    if e.[0] = '{' then "(" ^ e ^ ")" else e
  else "{\n" ^ body ^ "}"

(* [s] without the parentheses around the whole of it, if it has them. *)
let unparen s =
  let n = String.length s in
  if n < 2 || s.[0] <> '(' || s.[n - 1] <> ')' then s
  else
    (* Whether the parenthesis at 0 closes at n - 1. *)
    let rec go i depth quoted escaped =
      if i >= n then false
      else
        let c = s.[i] in
        if quoted then go (i + 1) depth (not escaped && c <> '"') (c = '\\' && not escaped)
        else
          match c with
          | '"' -> go (i + 1) depth true false
          | '(' -> go (i + 1) (depth + 1) false false
          | ')' -> if depth = 1 then i = n - 1 else go (i + 1) (depth - 1) false false
          | _ -> go (i + 1) depth false false
    in
    if go 0 0 false false then String.sub s 1 (n - 2) else s

let rec value v =
  match resolve v with
  | Var x -> ( match List.find_opt (fun (y, _, _) -> y = x) !pending with Some (_, j, _) -> j | None -> atom (name_js x))
  | Num n ->
      let s = js_number n in
      if s.[0] = '-' then { s; p = 15 } else atom s
  | Str s -> atom (js_string s)
  | Bool b -> atom (string_of_bool b)
  | Null -> atom "null"
  | Undefined -> atom "undefined"
  | Lam l -> { s = lam l; p = 2 }

and params_js l =
  let n = List.length l.params in
  String.concat ", " (List.mapi (fun i (x, _) -> (if l.rest && i = n - 1 then "..." else "") ^ mangle x) l.params)

and lam l =
  let params = params_js l in
  "(" ^ params ^ ") => " ^ concise (lam_body [] l)

(* A loop used other than as inline_loop: a function whose body is a while
   loop. *)
and loop_lam f l =
  let t = target `Fn f l "continue" in
  let checks, body = lam_parts [ (f, t) ] l in
  let params = List.map (fun (_, c) -> Option.get c) t.slots in
  "(" ^ String.concat ", " params ^ ") => {\n" ^ while_loop f t (params_from t ^ checks) body ^ "}"

(* A function's body, with its parameters' checks in the instrumented mode.
   [tails] are the targets the body may jump to: only its own loop's. *)
and lam_body tails l =
  let checks, body = lam_parts tails l in
  checks ^ body

and lam_parts tails l =
  let saved = !targets and saved_pending = !pending in
  targets := tails;
  pending := [];
  let checks = param_checks l in
  if !instr <> None then instr_rets := l.ret :: !instr_rets;
  let own = List.map (fun (_, t) -> t.label) tails in
  let body =
    scoped own
      (match own with [ x ] -> Some x | _ -> None)
      (fun () ->
        (* A loop that is a function: after its while, nothing. *)
        (match tails with [ (f, _) ] -> loop_top := Some (f, [], None) | _ -> ());
        expr Ret l.body)
  in
  if !instr <> None then instr_rets := List.tl !instr_rets;
  targets := saved;
  pending := saved_pending;
  (checks, body)

(* A loop's while: while (true) around its body, or, when the body is an if
   whose else leaves the loop, while (cond) around the if's then, and the
   else after it. The label goes when nothing names it. [head] is what each
   pass runs first. *)
and while_loop f t head body =
  let label code = if contains_sub code ("continue " ^ t.label ^ ";") then t.label ^ ": " else "" in
  match !last_if with
  | Some (full, cond, a, _, b_core, Some b) when head = "" && full = body && not (occurs f b_core) ->
      label (a ^ b) ^ "while (" ^ unparen cond ^ ") {\n" ^ a ^ "}\n" ^ b
  | _ -> label (head ^ body) ^ "while (true) {\n" ^ head ^ body ^ "}\n"

and param_checks l =
  match !instr with
  | None -> ""
  | Some _ ->
      String.concat ""
        (List.map (fun (x, t) -> check_js (mangle x) t (!instr_fn ^ ": parameter " ^ x ^ " should be in " ^ CorePrint.show_ty t) ^ ";\n") l.params)

(* The parameters of a loop's pass or a join point's body that are copied
   from the printer's variables, bound afresh. *)
and params_from t =
  String.concat ""
    (List.filter_map (fun (x, c) -> match c with Some c when c <> mangle x -> Some ("const " ^ mangle x ^ " = " ^ c ^ ";\n") | _ -> None) t.slots)

(* The variables v reads, through the expression waiting for it. *)
and reads v =
  match resolve v with
  | Var y -> (
      match List.find_opt (fun (z, _, _) -> z = y) !pending with
      | Some (_, _, e) -> List.concat_map (fun z -> reads (Var z)) (evars e)
      | None -> [ mangle y ])
  | _ -> []

(* Set a target's parameters to [args], in order: on entering a loop
   ([init], which declares them) or before a jump. A parameter already
   holding its argument is not set. When an argument reads a variable set
   before it, every argument is computed first. An argument for a parameter
   nothing reads is run only if it is a call or read waiting to be printed. *)
and assign ~init t args =
  let pre, items =
    render_with ~keep:false
      (List.concat_map (fun a -> evars (Val a)) args)
      (fun () ->
        List.map (fun a -> (value a, reads a, match resolve a with Var y -> waiting y | _ -> false)) args)
  in
  let items = List.map2 (fun (x, c) (j, r, run) -> (x, c, j, r, run)) t.slots items in
  let sets c j = match c with Some c -> c <> j.s | None -> false in
  let rec hazard seen = function
    | [] -> false
    | (_, c, j, r, _) :: rest ->
        List.exists (fun v -> List.mem v seen) r || hazard (if sets c j then Option.get c :: seen else seen) rest
  in
  let set x c v = (if init && not (c = mangle x && Hashtbl.mem merged x) then "let " else "") ^ c ^ " = " ^ v ^ ";\n" in
  let skip j run = if run then dest_of Drop j else "" in
  if hazard [] items then begin
    let temps =
      List.map
        (fun (x, c, j, _, run) ->
          if sets c j then begin
            incr next_n;
            let v = "__v" ^ string_of_int !next_n in
            ("const " ^ v ^ " = " ^ j.s ^ ";\n", set x (Option.get c) v)
          end
          else if c = None then (skip j run, "")
          else ("", ""))
        items
    in
    pre ^ String.concat "" (List.map fst temps) ^ String.concat "" (List.map snd temps)
  end
  else
    pre
    ^ String.concat ""
        (List.map (fun (x, c, j, _, run) -> if sets c j then set x (Option.get c) j.s else if c = None then skip j run else "") items)

(* A tail call of a target: set the next arguments, then jump. *)
and jump t args =
  let go =
    if List.mem t.label !ends then ""
    else if t.jump = "continue" && !innermost = Some t.label then "continue;\n"
    else t.jump ^ " " ^ t.label ^ ";\n"
  in
  assign ~init:false t args ^ go

and with_target f t k =
  let saved = !targets in
  targets := (f, t) :: saved;
  let r = k () in
  targets := saved;
  r

and dest_of d j =
  match d with
  | Ret -> (
      match (!instr, !instr_rets) with
      | Some _, t :: _ -> "return " ^ check_js j.s t (!instr_fn ^ ": the result should be in " ^ CorePrint.show_ty t) ^ ";\n"
      | _ -> "return " ^ j.s ^ ";\n")
  | To x -> mangle x ^ " = " ^ j.s ^ ";\n"
  | Drop -> (if j.s.[0] = '{' then "(" ^ j.s ^ ")" else j.s) ^ ";\n"

(* An expression a single JavaScript expression prints: no statements. *)
and is_exp = function Val _ | TApp _ | Poly _ | Read _ | New _ | NewWith _ | App _ | AppSpread _ -> true | _ -> false

and exp ~drop e =
  match e with
  | Val v | TApp (v, _) | Poly (v, _, _) -> value v
  | Read (v, k) -> field_of (value v) k
  | New (tok, inits) -> row tok inits
  | NewWith (c, _, args, inits) ->
      (* The library constructor builds the object, with the class's
         prototype when it is an instance of one; the fields follow. *)
      let g =
        match Hashtbl.find_opt prims c with
        | Some (Some (Construct k)) -> global_path [ k ]
        | _ -> invalid_arg ("CoreJs: " ^ c ^ " is not a library constructor")
      in
      let args = List.map (fun a -> wrap 2 (value a)) args in
      let cls = instance_of inits in
      let base =
        match cls with
        | Some cl -> "Reflect.construct(" ^ wrap 2 g ^ ", [" ^ String.concat ", " args ^ "], " ^ name_js cl.cname ^ ")"
        | None -> "new " ^ wrap 20 g ^ "(" ^ String.concat ", " args ^ ")"
      in
      let hide i = is_brand i.ikey || match (cls, i.ikey) with Some cl, Row.Name k -> List.mem k cl.hidden | _ -> false in
      let obj is = "{ " ^ String.concat ", " (List.map (fun i -> prop_key i.ikey ^ ": " ^ wrap 2 (value i.ivalue)) is) ^ " }" in
      let hidden, fields = List.partition hide inits in
      atom ("__extend(" ^ base ^ ", " ^ (if fields = [] then "{}" else obj fields) ^ ", " ^ (if hidden = [] then "{}" else obj hidden) ^ ")")
  | App (f, args) -> (
      (* A call of a getter's or setter's slot, read just before, prints as
         the property, which the instance's class reaches through the slot. *)
      let slot =
        match resolve f with
        | Var t -> (
            match List.find_opt (fun (y, _, _) -> y = t) !pending with
            | Some (_, j, Read (_, Row.Name k)) -> (
                match accessor_slot k with
                | Some (kind, x) ->
                    let suffix = "[" ^ js_string k ^ "]" in
                    let n = String.length j.s and m = String.length suffix in
                    if n > m && String.sub j.s (n - m) m = suffix then Some (atom (String.sub j.s 0 (n - m)), kind, x) else None
                | None -> None)
            | _ -> None)
        | _ -> None
      in
      let args = List.map value args in
      match (slot, args) with
      | Some (o, `Get, x), [] -> dot o x
      | Some (o, `Set, x), [ a ] when drop -> { s = (dot o x).s ^ " = " ^ wrap 2 a; p = 2 }
      | _ -> (
          let inline =
            match resolve f with
            | Var p when Hashtbl.mem prims p && not (Hashtbl.mem foreign p) ->
                JsPrims.inline ~global:global_path ~drop p (Hashtbl.find prims p) args
            | _ -> None
          in
          match inline with Some j -> j | None -> call (value f) args))
  | AppSpread (f, args) ->
      let n = List.length args in
      let f = value f in
      atom (wrap 20 f ^ "(" ^ String.concat ", " (List.mapi (fun i a -> (if i = n - 1 then "..." else "") ^ wrap 2 (value a)) args) ^ ")")
  | _ -> invalid_arg "CoreJs.exp"

(* A cast's test, on a value no expression is waiting for. *)
and cast_check t v =
  let s = wrap 20 (value v) in
  "if (!(" ^ unparen (test s t) ^ ")) throw new CastError(" ^ js_string ("cast to " ^ CorePrint.show_ty t ^ " failed") ^ ");\n"

(* Whether v is waiting for a primitive's call whose result is a boolean. *)
and boolean_valued v =
  match resolve v with
  | Var x -> (
      match List.find_opt (fun (y, _, _) -> y = x) !pending with
      | Some (_, _, App (f, _)) -> (
          match resolve f with Var p -> Hashtbl.mem prims p && List.mem p JsPrims.boolean | _ -> false)
      | _ -> false)
  | _ -> false

and expr d e =
  match e with
  | App (Var g, args) when d = Ret && List.mem_assoc g !targets -> jump (List.assoc g !targets) args
  (* A constant or a name bound and never used: nothing to print. *)
  | Let (x, Val (Undefined | Null | Num _ | Str _ | Bool _ | Var _), b) when count uses x = 0 && count binds x = 1 -> expr d b
  | Let (j, Val (Lam l), m) when d = Ret && is_join j l m ->
      let pre = flush () in
      let t = target `Join j l "break" in
      let vars = List.filter_map (fun (x, c) -> match c with Some c when not (c = mangle x && Hashtbl.mem merged x) -> Some c | _ -> None) t.slots in
      (* Every way through the block ends in a jump, return, or throw, so
         nothing waits to be printed after it. *)
      let inner = with_target j t (fun () -> scoped [ t.label ] !innermost (fun () -> expr Ret m)) in
      ignore (flush ());
      let after = expr Ret l.body in
      (* With no jump left naming it, the label goes, and the braces too
         when no name in the block could clash with one after it. *)
      let block =
        if contains_sub inner ("break " ^ t.label ^ ";") then t.label ^ ": {\n" ^ inner ^ "}\n"
        else if bound_once m then inner
        else "{\n" ^ inner ^ "}\n"
      in
      pre ^ (if vars = [] then "" else "let " ^ String.concat ", " vars ^ ";\n") ^ block ^ params_from t ^ param_checks l ^ after
  | LetRec _ when d = Ret && inline_loop e <> None -> (
      match inline_loop e with
      | Some (f, l, args) ->
          let t = target `Loop f l "continue" in
          let init = assign ~init:true t args in
          let head = params_from t ^ param_checks l in
          let outer = (f, !ends, !innermost) in
          let body =
            with_target f t (fun () ->
                scoped [ t.label ] (Some t.label) (fun () ->
                    loop_top := Some outer;
                    expr Ret l.body))
          in
          init ^ while_loop f t head body
      | None -> assert false)
  | Let ("_", rhs, body) ->
      let a = expr Drop rhs in
      let b = expr d body in
      a ^ b
  | Let (x, Cast (t, v), body) when single x && (match resolve v with Var y -> count binds y <= 1 | Lam _ -> false | _ -> true) ->
      (* After the waiting expressions are printed, v is a variable. *)
      let pre = flush () in
      let check = cast_check t v in
      Hashtbl.replace aliases x v;
      let b = expr d body in
      pre ^ check ^ b
  | Let (x, (Val v | TApp (v, _) | Poly (v, _, _)), body) when single x && alias_target v ->
      Hashtbl.replace aliases x v;
      expr d body
  | Let (x, rhs, body) when is_exp rhs && single x && count uses x = 1 ->
      let pre, j = render_with ~keep:true (evars rhs) (fun () -> exp ~drop:false rhs) in
      pending := !pending @ [ (x, j, rhs) ];
      let b = expr d body in
      pre ^ b
  | Let (x, rhs, body) when is_exp rhs && single x && count uses x = 0 ->
      let a = expr Drop rhs in
      let b = expr d body in
      a ^ b
  | Let (x, rhs, body) when is_exp rhs ->
      let pre, j = render_with ~keep:false (evars rhs) (fun () -> exp ~drop:false rhs) in
      let check = binder_check x in
      let b = expr d body in
      let bind = if Hashtbl.mem merged x && j.s = mangle x then "" else decl x ^ mangle x ^ " = " ^ j.s ^ ";\n" in
      pre ^ bind ^ check ^ b
  | Let (x, rhs, body) ->
      let pre = flush () in
      let a = expr (To x) rhs in
      let check = binder_check x in
      let b = expr d body in
      pre ^ (if Hashtbl.mem merged x then "" else "let " ^ mangle x ^ ";\n") ^ a ^ check ^ b
  | LetRec ([ (f, _, l) ], body) when is_loop f l ->
      let pre = flush () in
      let fn = loop_lam f l in
      let b = expr d body in
      pre ^ "const " ^ mangle f ^ " = " ^ fn ^ ";\n" ^ b
  | LetRec (bs, body) ->
      let pre = flush () in
      let fns = List.map (fun (f, _, l) -> "const " ^ mangle f ^ " = " ^ lam l ^ ";\n") bs in
      let b = expr d body in
      pre ^ String.concat "" fns ^ b
  | Write (v, k, w) ->
      let pre, (o, x) = render_with ~keep:false (evars e) (fun () -> (field_of (value v) k, value w)) in
      pre ^ o.s ^ " = " ^ wrap 2 x ^ ";\n" ^ (match d with Drop -> "" | _ -> dest_of d (atom "undefined"))
  | Raise v ->
      let pre, j = render_with ~keep:false (evars e) (fun () -> value v) in
      pre ^ "throw " ^ j.s ^ ";\n"
  | RaiseTE v ->
      let pre, j = render_with ~keep:false (evars e) (fun () -> value v) in
      pre ^ "throw new __TE(" ^ wrap 2 j ^ ");\n"
  | Cast (t, v) ->
      let pre = flush () in
      let check = cast_check t v in
      pre ^ check ^ (match d with Drop -> "" | _ -> dest_of d (value v))
  | Match (v, [ (PType (Lit (LBool true)), a); (PWild, b) ]) ->
      (* An if: the test prints the value once, so it may take it in. *)
      let pre, cond =
        render_with ~keep:false (evars (Val v)) (fun () ->
            if boolean_valued v then (value v).s else (binary "===" 9 (value v) (atom "true")).s)
      in
      let top = !loop_top in
      loop_top := None;
      let a_js = expr d a in
      let b_js = expr d b in
      (* The else after the loop, if this if is the loop's body. *)
      let b_out =
        match top with
        | Some (f, e, i) when pre = "" && not (occurs f b) -> Some (scoped e i (fun () -> expr d b))
        | _ -> None
      in
      let code =
        if b_js = "" then pre ^ "if (" ^ cond ^ ") {\n" ^ a_js ^ "}\n"
        else if a_js = "" then pre ^ "if (!(" ^ unparen cond ^ ")) {\n" ^ b_js ^ "}\n"
        else pre ^ "if (" ^ cond ^ ") {\n" ^ a_js ^ "} else {\n" ^ b_js ^ "}\n"
      in
      if pre = "" then last_if := Some (code, cond, a_js, b_js, b, b_out);
      code
  | Match (v, arms) ->
      let pre = flush () in
      let s = wrap 20 (value v) in
      pre ^ match_ d s arms
  | Leto (x, rhs, body) ->
      let pre = flush () in
      let x' = mangle x in
      let a = expr (To x) rhs in
      let check = binder_check x in
      let b = expr d body in
      pre ^ (if Hashtbl.mem merged x then "" else "let " ^ x' ^ ";\n") ^ "try {\n" ^ a ^ "} catch (__e) {\n" ^ x'
      ^ " = __e instanceof __TE ? __row(\"TE\", [[0, __e.v]]) : __row(\"UE\", [[0, __e]]);\n}\n" ^ check ^ b
  | (Val v | TApp (v, _) | Poly (v, _, _)) when d = Drop && (match resolve v with Var x -> not (waiting x) | _ -> true) -> flush ()
  | e ->
      let pre, j = render_with ~keep:false (evars e) (fun () -> exp ~drop:(d = Drop) e) in
      pre ^ dest_of d j

(* A getter's or setter's slot key, get%x or set%x. *)
and accessor_slot k =
  let n = String.length k in
  if n > 4 && String.sub k 0 4 = "get%" then Some (`Get, String.sub k 4 (n - 4))
  else if n > 4 && String.sub k 0 4 = "set%" then Some (`Set, String.sub k 4 (n - 4))
  else None

(* The class a row is an instance of: of the classes of the program whose
   brands it carries, the one below all the others. *)
and instance_of inits =
  let cs = List.filter_map (fun i -> match i.ikey with Row.Name k when is_brand i.ikey -> Hashtbl.find_opt classes (String.sub k 3 (String.length k - 3)) | _ -> None) inits in
  let rec ancestors c = c.cname :: (match c.parent with Some (Program_class p) -> (match Hashtbl.find_opt classes p with Some pc -> ancestors pc | None -> [ p ]) | _ -> []) in
  List.find_opt (fun c -> let a = ancestors c in List.for_all (fun d -> List.mem d.cname a) cs) cs

(* A tuple, a row tagged Array with only positional keys, is an array; a row
   with no token and no brand, an object literal; a row with the brand of a
   class of the program, an instance of its printed class. *)
and row tok inits =
  if is_tuple tok inits then atom ("[" ^ String.concat ", " (List.map (fun i -> wrap 2 (value i.ivalue)) (row_order tok inits)) ^ "]")
  else if inits = [] && tok <> Row.Anon then
    (* A token's own row, as a brand holds: the one shared value. *)
    match tok with Row.Tok c -> atom ("__tok(" ^ js_string c ^ ")") | Row.Anon -> assert false
  else if tok = Row.Anon && not (List.exists (fun i -> is_brand i.ikey) inits) then
    if inits = [] then atom "{}"
    else atom ("{ " ^ String.concat ", " (List.map (fun i -> prop_key i.ikey ^ ": " ^ wrap 2 (value i.ivalue)) inits) ^ " }")
  else if tok = Row.Anon && instance_of inits <> None then
    let c = Option.get (instance_of inits) in
    let hide i = is_brand i.ikey || match i.ikey with Row.Name k -> List.mem k c.hidden | _ -> false in
    let obj is = "{ " ^ String.concat ", " (List.map (fun i -> prop_key i.ikey ^ ": " ^ wrap 2 (value i.ivalue)) is) ^ " }" in
    let hidden, fields = List.partition hide inits in
    atom ("__inst(" ^ name_js c.cname ^ ", " ^ (if fields = [] then "{}" else obj fields) ^ ", " ^ obj hidden ^ ")")
  else
    let tag = match tok with Row.Anon -> "\"\"" | Row.Tok c -> js_string c in
    let field i = "[" ^ key_js i.ikey ^ ", " ^ wrap 2 (value i.ivalue) ^ "]" in
    atom ("__row(" ^ tag ^ ", [" ^ String.concat ", " (List.map field inits) ^ "])")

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

(* The arms of a match as an if chain. An arm that always matches is the
   last one printed: the else, or a plain block if it is the first. *)
and match_ d s arms =
  let rec go first = function
    | [] -> if first then "throw new Error(\"no arm matched\");\n" else "} else {\nthrow new Error(\"no arm matched\");\n}\n"
    | (p, body) :: rest ->
        let test, bs = pattern s p in
        let bindings = String.concat "" (List.map (fun (x, e) -> decl x ^ mangle x ^ " = " ^ e ^ ";\n") bs) in
        let code = expr d body in
        if test = "true" then
          if first then "{\n" ^ bindings ^ code ^ "}\n" else if bindings ^ code = "" then "}\n" else "} else {\n" ^ bindings ^ code ^ "}\n"
        else
          let others = go false rest in
          (if first then "if (" else "} else if (") ^ unparen test ^ ") {\n" ^ bindings ^ code ^ others
  in
  go true arms

(* Indent printed code by its brackets. The printer's own strings hold no
   newline, so each line is code. *)
let indent code =
  let depth = ref 0 in
  let line l =
    let t = String.trim l in
    if t = "" then ""
    else begin
      let n = String.length t in
      let rec lead i k = if i >= n then k else match t.[i] with '}' | ')' | ']' -> lead (i + 1) (k + 1) | ' ' -> lead (i + 1) k | _ -> k in
      let opens = ref 0 and closes = ref 0 and quoted = ref false and escaped = ref false in
      String.iter
        (fun c ->
          if !quoted then (if !escaped then escaped := false else if c = '\\' then escaped := true else if c = '"' then quoted := false)
          else match c with '"' -> quoted := true | '{' | '(' | '[' -> incr opens | '}' | ')' | ']' -> incr closes | _ -> ())
        t;
      let here = max 0 (!depth - lead 0 0) in
      depth := max 0 (!depth + !opens - !closes);
      String.make (2 * here) ' ' ^ t
    end
  in
  String.concat "\n" (List.map line (String.split_on_char '\n' code))

(* A top-level function: a declaration. A function returns undefined when
   its body ends, so it need not say so last. *)
let fun_decl name l =
  count_uses l;
  let restore = plan l in
  Hashtbl.reset aliases;
  pending := [];
  let body = drop_last "return undefined;\n" (lam_body [] l) in
  let code = indent ("function " ^ name ^ "(" ^ params_js l ^ ") {\n" ^ body ^ "}\n") in
  restore ();
  code


(* --- programs ----------------------------------------------------------------- *)

(* A primitive the JavaScript backend has no implementation of. *)
exception No_impl of string

(* Every name a declaration's code mentions, bound there or not. *)
let rec names_value acc = function Var x -> x :: acc | Lam l -> names_expr acc l.body | _ -> acc

and names_expr acc = function
  | Val v | Read (v, _) | Cast (_, v) | TApp (v, _) | Poly (v, _, _) | Raise v | RaiseTE v -> names_value acc v
  | App (f, args) | AppSpread (f, args) -> List.fold_left names_value (names_value acc f) args
  | Let (_, a, b) | Leto (_, a, b) -> names_expr (names_expr acc a) b
  | LetRec (bs, b) -> names_expr (List.fold_left (fun acc (_, _, l) -> names_expr acc l.body) acc bs) b
  | New (_, inits) -> List.fold_left (fun acc i -> names_value acc i.ivalue) acc inits
  | NewWith (c, _, args, inits) -> List.fold_left (fun acc i -> names_value acc i.ivalue) (List.fold_left names_value (c :: acc) args) inits
  | Write (v, _, w) -> names_value (names_value acc v) w
  | Match (v, arms) -> List.fold_left (fun acc (_, e) -> names_expr acc e) (names_value acc v) arms

let decl_names = function
  | Fun { lam = l; _ } -> names_expr [] l.body
  | Class { coriginal = Some o; _ } -> List.filter_map (function Core_name n -> Some n | _ -> None) o.refs
  | Class { parent = Some (Program_class p); _ } -> [ p ]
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

(* Every name the program binds, in order. *)
let program_names (all : program) =
  let acc = ref [] in
  let add x = acc := x :: !acc in
  let rec v = function Lam l -> lam l | _ -> ()
  and lam l =
    List.iter (fun (x, _) -> add x) l.params;
    e l.body
  and e = function
    | Val x | Read (x, _) | Cast (_, x) | TApp (x, _) | Poly (x, _, _) | Raise x | RaiseTE x -> v x
    | App (f, args) | AppSpread (f, args) ->
        v f;
        List.iter v args
    | Let (x, a, b) | Leto (x, a, b) ->
        add x;
        e a;
        e b
    | LetRec (bs, b) ->
        List.iter
          (fun (f, _, l) ->
            add f;
            lam l)
          bs;
        e b
    | New (_, inits) -> List.iter (fun i -> v i.ivalue) inits
    | NewWith (_, _, args, inits) ->
        List.iter v args;
        List.iter (fun i -> v i.ivalue) inits
    | Write (x, _, w) ->
        v x;
        v w
    | Match (x, arms) ->
        v x;
        List.iter
          (fun (p, b) ->
            List.iter add (pattern_vars p);
            e b)
          arms
  in
  List.iter
    (function
      | Fun { name; lam = l; _ } ->
          add name;
          lam l
      | Global { name; _ } | Skipped { name; _ } | Prim { name; _ } -> add name
      | Pred { name; _ } -> add ("%is." ^ name)
      | Class c -> add c.cname
      | Module _ -> ())
    all;
  List.rev !acc

(* Give every name of the program its identifier, the same in each module:
   first the names that already are identifiers, so they keep them. *)
let assign_names all =
  Hashtbl.reset idents;
  Hashtbl.reset taken;
  let names = program_names all in
  List.iter (fun x -> if candidate x = x then ignore (mangle x)) names;
  List.iter (fun x -> ignore (mangle x)) names

let reset instrument (all : program) =
  assign_names all;
  Hashtbl.reset prims;
  Hashtbl.reset prims_used;
  List.iter (function Prim { name; host; _ } -> Hashtbl.replace prims name host | _ -> ()) all;
  Hashtbl.reset aliases;
  pending := [];
  Hashtbl.reset used_preds;
  Hashtbl.reset checkers;
  Hashtbl.reset instr_preds;
  Hashtbl.reset foreign;
  Hashtbl.reset externals;
  Hashtbl.reset classes;
  List.iter (function Class c -> Hashtbl.replace classes c.cname c | _ -> ()) all;
  Hashtbl.reset constructed;
  let named (o : original) = List.iter (function Core_name n when Hashtbl.mem classes n -> Hashtbl.replace constructed n () | _ -> ()) o.refs in
  List.iter (function Skipped { original = Some o; _ } | Class { coriginal = Some o; _ } -> named o | _ -> ()) all;
  checker_bodies := [];
  fresh_n := 0;
  next_n := 0;
  instr := instrument;
  instr_rets := [];
  List.iter (function Pred { name; params; ty } -> Hashtbl.replace instr_preds name (params, ty) | _ -> ()) all

(* A class of the program. Its instances are built by its %new function,
   with its prototype, so instanceof and printing work as for tsc's output.
   When [exported], or named by original code, code outside the core can
   also build one with new, or extend it, and reach its static members. A
   class skipped whole is its original code. *)
let class_js (all : program) ~exported c =
  let name = name_js c.cname in
  let parent =
    match c.parent with
    | Some (Program_class p) -> " extends " ^ name_js p
    | Some (Library_class p) -> " extends " ^ (global_path [ p ]).s
    | None -> ""
  in
  let members =
    if not (exported || Hashtbl.mem constructed c.cname) then []
    else
      let prefix = c.cname ^ "%static%" in
      let n = String.length prefix in
      let statics =
        List.filter_map
          (fun d ->
            let dn = decl_name d in
            if String.length dn > n && String.sub dn 0 n = prefix then
              let m = js_string (String.sub dn n (String.length dn - n)) in
              match d with
              | Fun _ | Skipped _ -> Some ("  static [" ^ m ^ "](...a) { return " ^ name_js dn ^ "(...a); }\n")
              | Global _ ->
                  Some
                    ("  static get [" ^ m ^ "]() { return " ^ name_js dn ^ ".contents; }\n  static set [" ^ m ^ "](x) { " ^ name_js dn
                   ^ ".contents = x; }\n")
              | _ -> None
            else None)
          all
      in
      let has_new = List.exists (fun d -> decl_name d = c.cname ^ "%new" && match d with Fun _ | Skipped _ -> true | _ -> false) all in
      let ctor =
        if has_new then
          "  constructor(...a) {\n    const o = " ^ name_js (c.cname ^ "%new") ^ "(...a);\n    Object.setPrototypeOf(o, new.target.prototype);\n    return o;\n  }\n"
        else "  constructor() { throw new TypeError(" ^ js_string ("cannot construct " ^ c.cname) ^ "); }\n"
      in
      ctor :: statics
  in
  (* Its getters and setters, through the instance's slots. *)
  let accessors =
    List.map (fun x -> "  get " ^ x ^ "() { return this[" ^ js_string ("get%" ^ x) ^ "](); }\n") c.getters
    @ List.map (fun x -> "  set " ^ x ^ "(v) { this[" ^ js_string ("set%" ^ x) ^ "](v); }\n") c.setters
  in
  let members = members @ accessors in
  "\nclass " ^ name ^ parent ^ " {" ^ (if members = [] then "}\n" else "\n" ^ String.concat "" members ^ "}\n")

(* The declarations [own] of a module, and the primitives, tests, and checks
   their code uses. [live] are cells an ES module exports, backed by a
   variable the export names, so an importer sees each write. *)
let module_body ?(exported = []) (all : program) (own : decl list) live =
  let b = Buffer.create 4096 in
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
            Buffer.add_string b ("\n" ^ fun_decl (mangle name) l)
        | Skipped { name; original = Some o; _ } -> Buffer.add_string b ("const " ^ mangle name ^ " = " ^ original_js o ^ ";\n")
        | Skipped { name; _ } -> Buffer.add_string b ("const " ^ mangle name ^ " = __skipped(" ^ js_string name ^ ");\n")
        | Class ({ coriginal = Some o; _ } as c) -> Buffer.add_string b ("\nconst " ^ mangle c.cname ^ " = " ^ original_js o ^ ";\n")
        | Class c -> Buffer.add_string b (class_js all ~exported:(List.mem c.cname exported) c)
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
  (* The primitives the code uses as values; a call printed inline. *)
  let head = Buffer.create 256 in
  List.iter
    (function
      | Prim { name; host; _ } when Hashtbl.mem prims_used name -> (
          match JsPrims.impl name host with
          | Some body -> Buffer.add_string head ("const " ^ mangle name ^ " = " ^ body ^ ";\n")
          | None -> raise (No_impl name))
      | _ -> ())
    all;
  Buffer.contents head ^ Buffer.contents b

let is_main name = String.length name > 5 && String.sub name 0 5 = "main%"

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
  let code = head ^ body ^ "\n" ^ String.concat "" mains in
  runtime_for code ^ code

(* A module's path as another module imports it. *)
let relative ~from ~target =
  let split p = List.filter (fun s -> s <> "" && s <> ".") (String.split_on_char '/' p) in
  let rec strip a b = match (a, b) with x :: a', y :: b' when x = y -> strip a' b' | _ -> (a, b) in
  let a, b = strip (split (Filename.dirname from)) (split target) in
  let ups = List.map (fun _ -> "..") a in
  let path = String.concat "/" (ups @ b) in
  if ups = [] then "./" ^ path else path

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
      | Class c -> Hashtbl.replace module_of c.cname c.csrc.file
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
          (function Global { src; _ } | Fun { src; _ } | Skipped { src; _ } -> src.file = m.file | Class c -> c.csrc.file = m.file | _ -> false)
          p
      in
      (* The program modules it loads: its imports in source order, then any
         other module defining a name its code uses. *)
      let export_refs =
        List.concat_map
          (fun e ->
            match e.what with
            | Is_value (Core_name n) | Is_cell n -> [ n ]
            | Is_class c -> [ c ]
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
                 | Global { name; _ } | Fun { name; _ } | Skipped { name; _ } | Class { cname = name; _ } ->
                     Some ("get " ^ mangle name ^ "() { return " ^ mangle name ^ "; }")
                 | _ -> None)
               own)
        ^ " }"
      in
      let live = if m.format = Esm then List.filter_map (fun e -> match e.what with Is_cell c when elsewhere c = None -> Some c | _ -> None) m.exports else [] in
      let exported = List.filter_map (fun e -> match e.what with Is_class c -> Some c | _ -> None) m.exports in
      let body = module_body ~exported p own live in
      let shims =
        String.concat ""
          (List.map
             (fun e ->
               match e.what with
               | Is_enum ms -> "const __enum_" ^ e.ename ^ " = " ^ enum_object ms ^ ";\n"
               | _ -> "")
             m.exports)
      in
      instr := None;
      let export_js e =
        match e.what with
        | Is_value r -> ref_js r
        | Is_cell c -> name_js c ^ ".contents"
        | Is_class c -> name_js c
        | Is_enum _ -> "__enum_" ^ e.ename
      in
      let main = match m.main with Some n -> "\n" ^ mangle n ^ "();\n" | None -> "" in
      let code =
        match m.format with
        | Script -> head ^ body ^ shims ^ main
        | Cjs ->
            let exports =
              String.concat ""
                (List.map
                   (fun e ->
                     "Object.defineProperty(exports, " ^ js_string e.ename ^ ", { enumerable: true, get: () => " ^ export_js e ^ " });\n")
                   m.exports)
            in
            "Object.defineProperty(exports, \"__esModule\", { value: true });\n"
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
                       | Is_class c when elsewhere c = None -> mangle c
                       | Is_enum _ -> "__enum_" ^ e.ename
                       | _ -> "__export" ^ string_of_int i
                     in
                     let bind = if String.length local > 8 && String.sub local 0 8 = "__export" then "const " ^ local ^ " = " ^ export_js e ^ ";\n" else "" in
                     bind ^ "export { " ^ (if local = e.ename then local else local ^ " as " ^ e.ename) ^ " };\n")
                   m.exports)
            in
            "export const __tshl = " ^ links ^ ";\n" ^ head ^ body ^ shims ^ main ^ exports
      in
      (Filename.concat m.root m.out, runtime_for code ^ code))
    mods
