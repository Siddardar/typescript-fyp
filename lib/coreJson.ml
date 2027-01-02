(* Reading the core from the JSON the front end writes.

   The format is the direct serialisation of Core: one object per
   constructor, with its kind in a one-letter field ("t" for types, "v" for
   values, "e" for expressions, "p" for patterns, "d" for declarations).
   Anything else is rejected with the path to the offending node, so a front
   end bug shows up here rather than as a confusing type error later. *)

open Core

exception Malformed of string

type json = Yojson.Safe.t

let fail fmt = Printf.ksprintf (fun s -> raise (Malformed s)) fmt

let field name (j : json) =
  match j with
  | `Assoc kvs -> (
      match List.assoc_opt name kvs with
      | Some v -> v
      | None -> fail "missing field %S in %s" name (Yojson.Safe.to_string j))
  | _ -> fail "expected an object with field %S, got %s" name (Yojson.Safe.to_string j)

let field_opt name (j : json) =
  match j with
  | `Assoc kvs -> ( match List.assoc_opt name kvs with Some `Null | None -> None | v -> v)
  | _ -> None

let string (j : json) = match j with `String s -> s | _ -> fail "expected a string, got %s" (Yojson.Safe.to_string j)
let int (j : json) = match j with `Int i -> i | _ -> fail "expected an integer, got %s" (Yojson.Safe.to_string j)

let number (j : json) =
  match j with
  | `Int i -> float_of_int i
  | `Float f -> f
  | _ -> fail "expected a number, got %s" (Yojson.Safe.to_string j)

let bool (j : json) = match j with `Bool b -> b | _ -> fail "expected a boolean, got %s" (Yojson.Safe.to_string j)
let list f (j : json) = match j with `List xs -> List.map f xs | _ -> fail "expected a list, got %s" (Yojson.Safe.to_string j)
let kind tag j = string (field tag j)

(* An absent list field is the empty list. *)
let list_opt f = function None -> [] | Some j -> list f j

(* "" is the anonymous token, shared by every anonymous row. *)
let token j = match string j with "" -> Row.Anon | c -> Row.Tok c

let key j =
  match field_opt "registered" j with
  | Some s ->
      if field_opt "name" j <> None || field_opt "pos" j <> None then fail "a symbol key cannot have another label";
      Row.Registered (string s)
  | None -> match (field_opt "name" j, field_opt "pos" j) with
  | Some n, None -> Row.Name (string n)
  | None, Some i -> Row.Pos (int i)
  | Some n, Some i -> Row.Composite (string n, int i)
  | None, None -> fail "a key needs a name, a position, or both"

let mode j =
  match string j with
  | "imm" -> Imm
  | "mut" -> Mut
  | "ro" -> Ro
  | m -> fail "unknown field mode %S" m

let base j =
  match string j with
  | "Float" -> Number
  | "Str" -> String
  | "Bool" -> Boolean
  | b -> fail "unknown base type %S" b

let lit j =
  match (field_opt "str" j, field_opt "num" j, field_opt "bool" j) with
  | Some s, None, None -> LStr (string s)
  | None, Some n, None -> LNum (number n)
  | None, None, Some b -> LBool (bool b)
  | _ -> fail "a literal type needs exactly one of str, num, bool"

let rec ty j =
  match kind "t" j with
  | "top" -> Top
  | "bot" -> Bot
  | "base" -> Base (base (field "b" j))
  | "lit" -> Lit (lit j)
  | "token" -> Token (token (field "tok" j))
  | "row" ->
      let kind = if bool (field "open" j) then Row.Open else Row.Closed in
      Row { kind; fields = list row_field (field "fields" j) }
  | "arrow" -> Arrow (list ty (field "params" j), ty (field "ret" j))
  | "and" -> connective (fun a b -> And (a, b)) Top j
  | "or" -> connective (fun a b -> Or (a, b)) Bot j
  | "not" -> Not (ty (field "a" j))
  | "pred" -> Pred (string (field "name" j), list_opt ty (field_opt "args" j))
  | "tvar" -> TVar (string (field "name" j))
  | "forall" -> Forall (list string (field "vars" j), ty (field "body" j))
  | t -> fail "unknown type form %S" t

(* "and" and "or" carry a list, folded left; the empty list is the unit. *)
and connective op unit j =
  match list ty (field "args" j) with [] -> unit | t :: ts -> List.fold_left op t ts

and row_field j = { key = key (field "key" j); mode = mode (field "mode" j); ty = ty (field "ty" j) }

let param j = (string (field "x" j), ty (field "ty" j))

let rec value j =
  match kind "v" j with
  | "var" -> Var (string (field "x" j))
  | "num" -> Num (number (field "n" j))
  | "str" -> Str (string (field "s" j))
  | "bool" -> Bool (bool (field "b" j))
  | "null" -> Null
  | "undefined" -> Undefined
  | "lam" -> Lam (lam j)
  | v -> fail "unknown value form %S" v

and lam j =
  {
    tparams = list_opt string (field_opt "tparams" j);
    params = list param (field "params" j);
    ret = ty (field "ret" j);
    body = expr (field "body" j);
    rest = (match field_opt "rest" j with Some b -> bool b | None -> false);
  }

and expr j =
  match kind "e" j with
  | "val" -> Val (value (field "v" j))
  | "app" -> (
      let f = value (field "f" j) and args = list value (field "args" j) in
      match field_opt "spread" j with Some (`Bool true) -> AppSpread (f, args) | _ -> App (f, args))
  | "let" -> Let (string (field "x" j), expr (field "rhs" j), expr (field "body" j))
  | "letrec" ->
      let bind b =
        match value (field "lam" b) with
        | Lam l -> (string (field "x" b), ty (field "ty" b), l)
        | _ -> fail "let rec binds a function"
      in
      LetRec (list bind (field "binds" j), expr (field "body" j))
  | "new" ->
      let init i =
        { ikey = key (field "key" i); imode = mode (field "mode" i); ity = ty (field "ty" i); ivalue = value (field "v" i) }
      in
      New (token (field "tok" j), list init (field "fields" j))
  | "newWith" ->
      let init i =
        { ikey = key (field "key" i); imode = mode (field "mode" i); ity = ty (field "ty" i); ivalue = value (field "v" i) }
      in
      NewWith (string (field "prim" j), list_opt ty (field_opt "targs" j), list value (field "args" j), list init (field "fields" j))
  | "read" -> Read (value (field "v" j), key (field "key" j))
  | "write" -> Write (value (field "v" j), key (field "key" j), value (field "rhs" j))
  | "match" ->
      let arm a = (pattern (field "p" a), expr (field "body" a)) in
      Match (value (field "v" j), list arm (field "arms" j))
  | "cast" -> Cast (ty (field "ty" j), value (field "v" j))
  | "poly" -> Poly (value (field "v" j), string (field "binder" j), list ty (field "tys" j))
  | "tapp" -> TApp (value (field "v" j), list ty (field "tys" j))
  | "raise" ->
      let v = value (field "v" j) in
      if Option.fold ~none:false ~some:bool (field_opt "tracked" j) then RaiseTE v else Raise v
  | "leto" -> Leto (string (field "x" j), expr (field "rhs" j), expr (field "body" j))
  | e -> fail "unknown expression form %S" e

and pattern j =
  match kind "p" j with
  | "wild" -> PWild
  | "var" -> PVar (string (field "x" j))
  | "type" -> PType (ty (field "ty" j))
  | "typed" -> PTyped (string (field "x" j), ty (field "ty" j))
  | "fields" ->
      let f x = (key (field "key" x), pattern (field "p" x)) in
      PFields (Option.map token (field_opt "tok" j), list f (field "fields" j))
  | p -> fail "unknown pattern form %S" p

let src j = { file = string (field "file" j); line = int (field "line" j) }

let host j =
  match kind "k" j with
  | "method" -> Method (string (field "name" j))
  | "get" -> Get (string (field "name" j))
  | "call" -> Call (list string (field "path" j))
  | "value" -> Value (list string (field "path" j))
  | "new" -> Construct (string (field "name" j))
  | k -> fail "unknown host member form %S" k

let rec decl j =
  match kind "d" j with
  | "pred" ->
      Pred { name = string (field "name" j); params = list_opt string (field_opt "params" j); ty = ty (field "ty" j) }
  | "global" -> Global { name = string (field "name" j); ty = ty (field "ty" j); src = src (field "src" j) }
  | "prim" ->
      Prim
        {
          name = string (field "name" j);
          tparams = list_opt string (field_opt "tparams" j);
          params = list ty (field "params" j);
          rest = Option.map ty (field_opt "rest" j);
          ret = ty (field "ret" j);
          host = Option.map host (field_opt "host" j);
        }
  | "fun" -> (
      match value (field "lam" j) with
      | Lam l -> Fun { name = string (field "name" j); lam = l; src = src (field "src" j) }
      | _ -> fail "a fun declaration holds a function")
  | "skipped" ->
      Skipped
        {
          name = string (field "name" j);
          ty = Option.map ty (field_opt "ty" j);
          reason = string (field "reason" j);
          src = src (field "src" j);
          original = Option.map original (field_opt "original" j);
        }
  | "class" ->
      let parent =
        Option.map
          (fun p ->
            match (field_opt "class" p, field_opt "library" p) with
            | Some c, None -> Program_class (string c)
            | None, Some c -> Library_class (string c)
            | _ -> fail "a parent is a class or a library class")
          (field_opt "parent" j)
      in
      Class
        {
          cname = string (field "name" j);
          parent;
          hidden = list_opt string (field_opt "hidden" j);
          getters = list_opt string (field_opt "getters" j);
          setters = list_opt string (field_opt "setters" j);
          csrc = src (field "src" j);
          coriginal = Option.map original (field_opt "original" j);
        }
  | "module" ->
      let format =
        match string (field "format" j) with
        | "script" -> Script
        | "cjs" -> Cjs
        | "esm" -> Esm
        | f -> fail "unknown module format %S" f
      in
      Module
        {
          file = string (field "file" j);
          root = string (field "root" j);
          out = string (field "out" j);
          format;
          imports = list import (field "imports" j);
          exports = list export (field "exports" j);
          main = Option.map string (field_opt "main" j);
        }
  | d -> fail "unknown declaration form %S" d

and ref_ j =
  match (field_opt "name" j, field_opt "module" j, field_opt "token" j, field_opt "brand" j) with
  | Some n, None, None, None -> Core_name (string n)
  | None, Some m, None, None -> External { modul = string m; path = list string (field "path" j) }
  | None, None, Some c, None -> Token_of (string c)
  | None, None, None, Some c -> Brand_test (string c)
  | _ -> fail "a reference names a core name, a module, a token, or a brand"

and original j = { js = string (field "js" j); refs = list ref_ (field "refs" j); self = bool (field "self" j) }

and import j =
  match (field_opt "file" j, field_opt "module" j) with
  | Some f, None -> Of_file (string f)
  | None, Some m -> Of_module (string m)
  | _ -> fail "an import names a file or a module"

and export j =
  let what =
    match (field_opt "value" j, field_opt "cell" j, field_opt "class" j, field_opt "enum" j) with
    | Some r, None, None, None -> Is_value (ref_ r)
    | None, Some c, None, None -> Is_cell (string c)
    | None, None, Some c, None -> Is_class (string c)
    | None, None, None, Some ms ->
        let member m =
          match m with
          | `List [ k; v ] -> (string k, match v with `String s -> Enum_str s | v -> Enum_num (number v))
          | _ -> fail "an enum member is a name and a value"
        in
        Is_enum (list member ms)
    | _ -> fail "an export is a value, a cell, a class, or an enum"
  in
  { ename = string (field "name" j); what }

let program (j : json) : program = list decl (field "decls" j)
let of_string s = program (Yojson.Safe.from_string s)
let of_file path = program (Yojson.Safe.from_file path)
