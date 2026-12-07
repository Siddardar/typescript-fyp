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

(* A field is immutable, mutable, or a read-only view of a mutable one. *)
type mode = Imm | Mut | Ro

type ty =
  | Top
  | Bot
  | Base of Ty.base  (* Number is the paper's Float: JavaScript has one number type *)
  | Lit of Ty.lit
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
   Λᾱ. λx. e, written as one node. *)
and lam = { tparams : string list; params : (string * ty) list; ret : ty; body : expr }

and expr =
  | Val of value
  | App of value * value list
  | Let of string * expr * expr
  | LetRec of (string * ty * lam) list * expr
  | New of Row.token * init list  (* row construction *)
  | Read of value * Row.label
  | Write of value * Row.label * value
  | Match of value * (pattern * expr) list
  | Cast of ty * value  (* a run-time test; fails with castError *)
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
  | Skipped of { name : string; ty : ty option; reason : string; src : src }
      (* a function the translation could not handle. Its body still runs,
         so it is trusted to respect [ty]; [None] when even its signature
         could not be translated *)

type program = decl list

let decl_name = function
  | Pred { name; _ } | Prim { name; _ } | Global { name; _ } | Fun { name; _ } | Skipped { name; _ } -> name

(* The row of an untracked exception, UE(v), and its payload's key. *)
let ue_token = Row.Tok "UE"
let ue_key = Row.Pos 0
let te_token = Row.Tok "TE"
