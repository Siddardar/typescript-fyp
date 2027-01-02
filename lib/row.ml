(* Row tokens and keys

   A row is a finite map from keys to fields, plus a tag. The tag is a token:
   anonymous for an object literal, or unique to one declaration. A key is a
   name, a position, or both. *)

type token =
  | Anon  (* "", the anonymous token *)
  | Tok of string  (* tok(C), unique to one declaration *)

(* Open: at least these fields. Closed: exactly these fields. *)
type kind = Open | Closed

type label =
  | Registered of string  (* Symbol.for, distinct from string keys *)
  | Name of string  (* f, a named field *)
  | Pos of int  (* i, an unnamed positional field, 0-based *)
  | Composite of string * int  (* f@i, a named positional field *)

(* Whether a field with key [field] answers a read of [demand]. *)
let answers field demand =
  match (field, demand) with
  | Registered f, Registered g -> f = g
  | Name f, Name g -> f = g
  | Pos i, Pos j -> i = j
  | Composite (f, i), Composite (g, j) -> f = g && i = j
  | Composite (f, _), Name g -> f = g
  | Composite (_, i), Pos j -> i = j
  | _ -> false

let name_of = function Name f | Composite (f, _) -> Some f | Pos _ | Registered _ -> None
let pos_of = function Pos i | Composite (_, i) -> Some i | Name _ | Registered _ -> None

let no_duplicates xs =
  let sorted = List.sort compare xs in
  let rec check = function a :: (b :: _ as rest) -> a <> b && check rest | _ -> true in
  check sorted

(* No two keys name the same field, so no read is answered twice. *)
let well_keyed keys =
  no_duplicates (List.filter_map (function Registered s -> Some s | _ -> None) keys)
  && no_duplicates (List.filter_map name_of keys) && no_duplicates (List.filter_map pos_of keys)

let show_token = function Anon -> {|""|} | Tok c -> "tok(" ^ c ^ ")"

let show_label = function
  | Registered f -> Printf.sprintf "[Symbol.for(%S)]" f
  | Name f -> f
  | Pos i -> string_of_int i
  | Composite (f, i) -> f ^ "@" ^ string_of_int i
