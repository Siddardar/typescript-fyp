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
