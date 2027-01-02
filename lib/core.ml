(* The core language

   The target of the TypeScript translation: the core of "Semantic Subtyping
   for Mutable Tagged Rows" (main_named.pdf), Fig. 2 for terms and Fig. 3 for
   types. One data form, the tagged row; one way to sequence, let; one way to
   branch, match.

   Operands are values, so A-normal form holds by construction: there is no
   way to build an application whose argument is itself an application.

   Three departures from Fig. 2, all for TypeScript:
   - functions and applications take several arguments, as JavaScript's do,
     where the paper takes one;
   - null and undefined are constants, standing for the bare rows of two
     nullary tokens, Null and Undefined (step 1 decision D2);
   - a global is a cell allocated before the program runs, for a top-level
     variable that functions read (the paper's front ends have no such
     variables to translate). *)

(* --- types (Fig. 3) ------------------------------------------------------- *)

(* JavaScript's primitive types, and their literals. *)
type base = String | Number | Boolean
type lit = LStr of string | LNum of float | LBool of bool

(* Every literal has exactly one base type. *)
let base_of_lit = function LStr _ -> String | LNum _ -> Number | LBool _ -> Boolean

(* A field is immutable, mutable, or a read-only view of a mutable one. *)
type mode = Imm | Mut | Ro

type ty =
  | Top
  | Bot
  | Base of base  (* Number is the paper's Float: JavaScript has one number type *)
  | Lit of lit
  | Token of Row.token  (* rows carrying this token; Tok "Null" is null *)
  | Row of { kind : Row.kind; fields : field list }
  | Arrow of ty list * ty
  | And of ty * ty
  | Or of ty * ty
  | Not of ty
  | Pred of string * ty list  (* a declared name, possibly recursive, applied to its arguments *)
  | TVar of string  (* a type variable, bound by a Forall, a polymorphic function, or a pred *)
  | Forall of string list * ty  (* the type of a polymorphic function *)

and field = { key : Row.label; mode : mode; ty : ty }

let null_ty = Token (Row.Tok "Null")
let undefined_ty = Token (Row.Tok "Undefined")

(* --- terms (Fig. 2) ------------------------------------------------------- *)

type value =
  | Var of string
  | Num of float
  | Str of string
  | Bool of bool
  | Null
  | Undefined
  | Lam of lam

(* [tparams] makes the function polymorphic: Fig. 2's type abstraction
   Λᾱ. λx. e, written as one node. With [rest], the last parameter, an
   array, holds the arguments from its position on, as a JavaScript rest
   parameter does: the core passes it one array (AppSpread), and code
   outside the core the arguments one by one. *)
and lam = { tparams : string list; params : (string * ty) list; ret : ty; body : expr; rest : bool }

and expr =
  | Val of value
  | App of value * value list
  | AppSpread of value * value list
      (* a call of a function with a rest parameter: the last argument is the
         array its rest parameter holds, passed as the arguments it holds *)
  | Let of string * expr * expr
  | LetRec of (string * ty * lam) list * expr
  | New of Row.token * init list  (* row construction *)
  | NewWith of string * ty list * value list * init list
      (* NewWith (c, ts, args, inits): the object the library constructor
         primitive c, at ts, builds from args, with inits added to it. It
         is new, so nothing else holds it: a class extending a library
         class, such as Map, builds its instances so *)
  | Read of value * Row.label
  | Write of value * Row.label * value
  | Match of value * (pattern * expr) list
  | Cast of ty * value  (* a run-time test; fails with castError *)
  | Poly of value * string * ty list  (* Λa. x or Λa. x[ts], erased to x *)
  | TApp of value * ty list  (* instantiate a polymorphic function, v [A] *)
  | Raise of value  (* an untracked exception, raise_UE v; type Bot *)
  | RaiseTE of value
      (* a tracked exception, raise_TE v: the row TE(v), an outcome that let
         passes on and leto binds. The front end uses it for a return, break,
         or continue that leaves a try block (main_named App. B, C.5) *)
  | Leto of string * expr * expr
      (* binds the outcome of the first expression, its value or the row
         UE(v) of an exception it raised; try/catch is built from it *)

and init = { ikey : Row.label; imode : mode; ity : ty; ivalue : value }

and pattern =
  | PWild
  | PVar of string
  | PType of ty  (* a discriminant type *)
  | PTyped of string * ty
  | PFields of Row.token option * (Row.label * pattern) list
      (* C(k = p, ...), or _(k = p, ...) when no token is given *)

(* --- programs ------------------------------------------------------------- *)

type src = { file : string; line : int }

(* The member of the host's standard library a primitive calls. Each backend
   decides how to reach it. A primitive without one is the core's own, such
   as num.add, and each backend implements it by name. *)
type host =
  | Method of string  (* r.m(...args), on the first argument *)
  | Get of string  (* r.f, on the only argument *)
  | Call of string list  (* a global function by its path, as Math.max *)
  | Value of string list  (* a global value by its path, as Number.MAX_VALUE *)
  | Construct of string  (* new C(...args), of a global class *)

type decl =
  | Pred of { name : string; params : string list; ty : ty }
  | Prim of { name : string; tparams : string list; params : ty list; rest : ty option; ret : ty; host : host option }
      (* trusted: a signature with no body *)
  | Global of { name : string; ty : ty; src : src }
      (* a cell, {mut contents: ty}, holding undefined until the program's
         main function initializes it *)
  | Fun of { name : string; lam : lam; src : src }
  | Skipped of { name : string; ty : ty option; reason : string; src : src; original : original option }
      (* a function the translation could not handle. Its body still runs,
         as [original], so it is trusted to respect [ty]; [None] when even
         its signature could not be translated *)
  | Class of cls
      (* a class of the program: no meaning in the core, where its instances
         are rows its %new function builds, but what a backend needs to give
         them a class of their own *)
  | Module of modul
      (* a source file: what a backend needs to write it as its own module *)

(* A class: its name, which its token and brand field (is%name) carry; its
   parent; the keys of its instances that are not data, method slots among
   them, which a backend hides from enumeration, as JavaScript keeps methods
   off its instances; and the properties it reads and writes through
   functions, its getters and setters. A class the translation skipped whole
   runs as its original code, [coriginal], a class expression; its %new
   function builds its instances with new. *)
and cls = {
  cname : string;
  parent : parent option;
  hidden : string list;
  getters : string list;
  setters : string list;
  csrc : src;
  coriginal : original option;
}

and parent = Program_class of string | Library_class of string  (* a class of the program; a global class, as Construct names it *)

(* A skipped function's source, as JavaScript, as tsc compiles it: a function
   expression. Each name it uses from the rest of the program is written
   __tshl_ref_i, for the i-th of [refs]. With [self], the core passes the
   function its receiver first, as for a method, and the code reads it as
   this. *)
and original = { js : string; refs : ref_ list; self : bool }

(* What original code reaches outside itself: a core name; a member of a
   module outside the program, such as an npm package, by its path from the
   module's exports ([] is the module itself); a class's token, the value its
   brand field holds; or the test of a class's brand, as instanceof. *)
and ref_ =
  | Core_name of string
  | External of { modul : string; path : string list }
  | Token_of of string
  | Brand_test of string

and modul = {
  file : string;  (* as [src.file] gives it *)
  root : string;  (* the directory [file] and [out] are relative to *)
  out : string;  (* where tsc would write its JavaScript *)
  format : format;
  imports : import list;  (* in source order, for the order modules load in *)
  exports : export list;
  main : string option;  (* the function running its top-level code *)
}

and format = Script | Cjs | Esm  (* no imports or exports; CommonJS; ES modules *)
and import = Of_file of string | Of_module of string  (* a program file; a module outside it *)

(* An exported name and what it is: a value, the contents of a cell, a class
   by its core name, or an enum's members. *)
and export = { ename : string; what : exported }

and exported =
  | Is_value of ref_
  | Is_cell of string
  | Is_class of string
  | Is_enum of (string * enum_value) list

and enum_value = Enum_num of float | Enum_str of string

type program = decl list

let decl_name = function
  | Pred { name; _ } | Prim { name; _ } | Global { name; _ } | Fun { name; _ } | Skipped { name; _ } -> name
  | Class c -> "class%" ^ c.cname
  | Module m -> "module%" ^ m.file

let modules (p : program) = List.filter_map (function Module m -> Some m | _ -> None) p

(* The row of an untracked exception, UE(v), and its payload's key. *)
let ue_token = Row.Tok "UE"
let ue_key = Row.Pos 0
let te_token = Row.Tok "TE"
