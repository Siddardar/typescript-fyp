(* The JavaScript backend's implementations of primitives. The core names a
   primitive and gives its type; this file says how JavaScript runs it. Like
   the signatures, these are trusted. *)

open Core

(* The core's own primitives, by name. A callback primitive of any arity runs
   the same way: JavaScript passes the element, index, and array, and a
   function that takes fewer ignores the rest. *)
let own =
  [
    ("console.log", "(...a) => console.log(...a)");
    ("num.add", "(a, b) => a + b");
    ("num.sub", "(a, b) => a - b");
    ("num.mul", "(a, b) => a * b");
    ("num.div", "(a, b) => a / b");
    ("num.mod", "(a, b) => a % b");
    ("num.neg", "(a) => -a");
    ("num.lt", "(a, b) => a < b");
    ("num.le", "(a, b) => a <= b");
    ("num.gt", "(a, b) => a > b");
    ("num.ge", "(a, b) => a >= b");
    ("str.concat", "(a, b) => a + b");
    ("str.lt", "(a, b) => a < b");
    ("str.le", "(a, b) => a <= b");
    ("str.gt", "(a, b) => a > b");
    ("str.ge", "(a, b) => a >= b");
    ("prim.eq", "(a, b) => a === b");
    ("prim.neq", "(a, b) => a !== b");
    ("bool.not", "(a) => !a");
    ("prim.typeof", "(a) => typeof a");
    ("prim.truthy", "(a) => !!a");
    ("str.length", "(s) => s.length");
    ("str.toUpperCase", "(s) => s.toUpperCase()");
    ("str.toLowerCase", "(s) => s.toLowerCase()");
    ("str.trim", "(s) => s.trim()");
    ("num.toFixed", "(n, d) => n.toFixed(d)");
    ("String", "(v) => String(v)");
    ("Number", "(v) => Number(v)");
    ("array.of", "(...xs) => xs");
    ("array.get", "(a, i) => a[i]");
    ("array.set", "(a, i, v) => { a[i] = v; }");
    ("array.length", "(a) => a.length");
    ("array.push", "(a, ...xs) => a.push(...xs)");
    ("array.pop", "(a) => a.pop()");
    ("array.indexOf", "(a, x) => a.indexOf(x)");
    ("array.includes", "(a, x) => a.includes(x)");
    ("array.join", "(a, s) => a.join(s)");
    ("array.sort", "(a, f) => a.sort(f)");
    ("array.reverse", "(a) => a.reverse()");
    ("array.slice", "(a, s, e) => a.slice(s, e)");
    ("dict.empty", "() => ({})");
    ("dict.get", "(d, k) => d[k]");
    ("dict.set", "(d, k, v) => { d[k] = v; }");
  ]
  @ List.concat_map
      (fun m -> List.map (fun suffix -> (Printf.sprintf "array.%s%s" m suffix, Printf.sprintf "(a, f) => a.%s(f)" m)) [ ""; "/0"; "/2"; "/3" ])
      [ "map"; "filter"; "forEach"; "some"; "every"; "find"; "findIndex" ]

let quote s = Yojson.Safe.to_string (`String s)
let path = function [] -> "globalThis" | p -> "globalThis" ^ String.concat "" (List.map (fun k -> "[" ^ quote k ^ "]") p)

let of_host = function
  | Method m -> Printf.sprintf "(r, ...a) => r[%s](...a)" (quote m)
  | Get f -> Printf.sprintf "(r) => r[%s]" (quote f)
  | Call p -> Printf.sprintf "(...a) => %s(...a)" (path p)
  | Value p -> Printf.sprintf "() => %s" (path p)
  | Construct c -> Printf.sprintf "(...a) => new %s(...a)" (path [ c ])

(* None when this backend cannot run the primitive. *)
let impl name host = match host with Some h -> Some (of_host h) | None -> List.assoc_opt name own

(* --- printing a call inline ---------------------------------------------------

   A call of a primitive prints as the JavaScript it runs, a * b or
   xs.length, rather than as a call of the function above. Each form
   evaluates its arguments once, left to right, as a call would. *)

(* A JavaScript expression and its precedence: 20 for a primary, member,
   call, or literal; 15 unary; 13 multiplicative; 12 additive; 10
   relational; 9 equality; 2 assignment or arrow function. *)
type jx = { s : string; p : int }

let atom s = { s; p = 20 }

(* [j] where an expression of precedence at least [need] is expected. *)
let wrap need j = if j.p < need then "(" ^ j.s ^ ")" else j.s

let valid_ident s =
  s <> ""
  && (match s.[0] with '0' .. '9' -> false | _ -> true)
  && String.for_all (function 'a' .. 'z' | 'A' .. 'Z' | '0' .. '9' | '_' | '$' -> true | _ -> false) s

(* o.k, or o["k"] for a key that is not an identifier. A number needs
   brackets before a dot: (1).toFixed. *)
let dot o k =
  let os = wrap 20 o in
  if valid_ident k then
    let os = match os.[0] with '0' .. '9' -> "(" ^ os ^ ")" | _ -> os in
    atom (os ^ "." ^ k)
  else atom (os ^ "[" ^ quote k ^ "]")

let index o i = atom (wrap 20 o ^ "[" ^ i.s ^ "]")
let call f args = atom (wrap 20 f ^ "(" ^ String.concat ", " (List.map (wrap 2) args) ^ ")")
let binary op p a b = { s = wrap p a ^ " " ^ op ^ " " ^ wrap (p + 1) b; p }

let unary op a =
  let o = wrap 15 a in
  (* - -1, not --1, which is a decrement. *)
  let o = if op = "-" && o.[0] = '-' then "(" ^ o ^ ")" else o in
  { s = op ^ o; p = 15 }

(* The core's own primitives whose result is always a boolean. *)
let boolean = [ "num.lt"; "num.le"; "num.gt"; "num.ge"; "str.lt"; "str.le"; "str.gt"; "str.ge"; "prim.eq"; "prim.neq"; "bool.not"; "prim.truthy" ]

(* A call of primitive [name] with [args], inline, or None to call the
   primitive's function instead. [global] prints a path from the global
   object. [drop] says the call's value is not used: a write prints as an
   assignment only then, since an assignment's value is the value written,
   and the primitive's is undefined. *)
let inline ~global ~drop name host args =
  let bin op p = match args with [ a; b ] -> Some (binary op p a b) | _ -> None in
  let un op = match args with [ a ] -> Some (unary op a) | _ -> None in
  let meth m = match args with r :: a -> Some (call (dot r m) a) | [] -> None in
  let get f = match args with [ r ] -> Some (dot r f) | _ -> None in
  match host with
  | Some (Method m) -> meth m
  | Some (Get f) -> get f
  | Some (Call p) -> Some (call (global p) args)
  | Some (Value p) -> if args = [] then Some (global p) else None
  | Some (Construct c) -> Some (atom ("new " ^ (call (global [ c ]) args).s))
  | None -> (
      match (name, args) with
      | "console.log", _ -> Some (call (atom "console.log") args)
      | ("num.add" | "str.concat"), _ -> bin "+" 12
      | "num.sub", _ -> bin "-" 12
      | "num.mul", _ -> bin "*" 13
      | "num.div", _ -> bin "/" 13
      | "num.mod", _ -> bin "%" 13
      | ("num.lt" | "str.lt"), _ -> bin "<" 10
      | ("num.le" | "str.le"), _ -> bin "<=" 10
      | ("num.gt" | "str.gt"), _ -> bin ">" 10
      | ("num.ge" | "str.ge"), _ -> bin ">=" 10
      | "prim.eq", _ -> bin "===" 9
      | "prim.neq", _ -> bin "!==" 9
      | "num.neg", _ -> un "-"
      | "bool.not", _ -> un "!"
      | "prim.typeof", [ a ] -> Some { s = "typeof " ^ wrap 15 a; p = 15 }
      | "prim.truthy", [ a ] -> Some { s = "!!" ^ wrap 15 a; p = 15 }
      | ("str.length" | "array.length"), _ -> get "length"
      | ("str.toUpperCase" | "str.toLowerCase" | "str.trim"), _ -> meth (String.sub name 4 (String.length name - 4))
      | "num.toFixed", _ -> meth "toFixed"
      | ("String" | "Number"), [ _ ] -> Some (call (atom name) args)
      | "array.of", _ -> Some (atom ("[" ^ String.concat ", " (List.map (wrap 2) args) ^ "]"))
      | ("array.get" | "dict.get"), [ a; i ] -> Some (index a i)
      | ("array.set" | "dict.set"), [ a; i; v ] when drop -> Some { s = (index a i).s ^ " = " ^ wrap 2 v; p = 2 }
      | "dict.empty", [] -> Some (atom "{}")
      | ("array.push" | "array.pop" | "array.indexOf" | "array.includes" | "array.join" | "array.sort" | "array.reverse" | "array.slice"), _ ->
          meth (String.sub name 6 (String.length name - 6))
      | _ when String.length name > 6 && String.sub name 0 6 = "array." -> (
          (* array.map, array.map/2, and the other callback primitives. *)
          let m = String.sub name 6 (String.length name - 6) in
          let m = match String.index_opt m '/' with Some i -> String.sub m 0 i | None -> m in
          match List.assoc_opt ("array." ^ m) own with Some _ -> meth m | None -> None)
      | _ -> None)
