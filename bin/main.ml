open Ts_hoare_logic

let usage () =
  prerr_endline "usage: main check <file>        type-check a program";
  prerr_endline "       main check-string <text>";
  prerr_endline "       main parse <file>        print the parsed AST";
  prerr_endline "       main parse-string <text>";
  prerr_endline "       main core <file.json | ->   read a translated program, check it is well formed, print it";
  prerr_endline "       main js <file.json | ->     type-check a translated program, then print it as JavaScript";
  prerr_endline "       main js --instrument <file.json | ->   the same, checking each binder's type as it runs";
  prerr_endline "       main emit [--instrument] <file.json | ->   type-check, then write each source file's JavaScript where tsc would";
  prerr_endline "       main typecheck <file.json | ->   type-check a translated program in the core";
  exit 1

let parse show f arg =
  match f arg with
  | ast -> print_endline (show ast)
  | exception Parser.Syntax_error msg ->
      prerr_endline ("syntax error: " ^ msg);
      exit 1

let check f arg =
  match f arg with
  | ast -> (
      match Check.run ast with
      | Ok () -> print_endline "ok"
      | Error msg ->
          prerr_endline ("type error: " ^ msg);
          exit 1)
  | exception Parser.Syntax_error msg ->
      prerr_endline ("syntax error: " ^ msg);
      exit 1

(* A translated program from the front end: print it in the paper's notation,
   then report anything ill-formed. *)
let core path =
  let read () = if path = "-" then CoreJson.of_string (In_channel.input_all stdin) else CoreJson.of_file path in
  match read () with
  | exception CoreJson.Malformed msg ->
      prerr_endline ("malformed core: " ^ msg);
      exit 1
  | exception Yojson.Json_error msg ->
      prerr_endline ("not JSON: " ^ msg);
      exit 1
  | prog -> (
      print_string (CorePrint.show_program prog);
      match CoreWf.check prog with
      | [] -> ()
      | errors ->
          List.iter (fun e -> prerr_endline ("ill-formed: " ^ e)) errors;
          exit 1)

(* A translated program as JavaScript, for running it next to the original.
   Only a program the core checker accepts is printed: what it runs is what
   was checked, with a run-time test wherever the core has a cast. *)
let js ?(instrument = false) path =
  let read () = if path = "-" then CoreJson.of_string (In_channel.input_all stdin) else CoreJson.of_file path in
  match read () with
  | exception CoreJson.Malformed msg ->
      prerr_endline ("malformed core: " ^ msg);
      exit 1
  | prog -> (
      let results, types = CoreCheck.program_types prog in
      match List.filter_map (fun (r : CoreCheck.result) -> Option.map (fun m -> (r.name, m)) r.error) results with
      | [] -> (
          match if instrument then CoreJs.program ~instrument:types prog else CoreJs.program prog with
          | js -> print_string js
          | exception CoreJs.No_impl name ->
              prerr_endline ("not printed: the JavaScript backend has no implementation of the primitive " ^ name);
              exit 1)
      | errors ->
          List.iter (fun (name, msg) -> prerr_endline ("type error in " ^ name ^ ": " ^ msg)) errors;
          prerr_endline "not printed: the core checker refused the program";
          exit 1)

(* Each source file of a translated program as its own JavaScript module,
   written where tsc would write it. Only a program the core checker accepts
   is written. *)
let emit ?(instrument = false) path =
  let read () = if path = "-" then CoreJson.of_string (In_channel.input_all stdin) else CoreJson.of_file path in
  match read () with
  | exception CoreJson.Malformed msg ->
      prerr_endline ("malformed core: " ^ msg);
      exit 1
  | prog -> (
      let results, types = CoreCheck.program_types prog in
      match List.filter_map (fun (r : CoreCheck.result) -> Option.map (fun m -> (r.name, m)) r.error) results with
      | errors when errors <> [] ->
          List.iter (fun (name, msg) -> prerr_endline ("type error in " ^ name ^ ": " ^ msg)) errors;
          prerr_endline "nothing written: the core checker refused the program";
          exit 1
      | _ -> (
          match if instrument then CoreJs.modules ~instrument:types prog else CoreJs.modules prog with
          | exception CoreJs.No_impl name ->
              prerr_endline ("nothing written: the JavaScript backend has no implementation of the primitive " ^ name);
              exit 1
          | [] ->
              prerr_endline "nothing written: the program names no modules";
              exit 1
          | files ->
              let rec mkdir_p d =
                if not (Sys.file_exists d) then begin
                  mkdir_p (Filename.dirname d);
                  Sys.mkdir d 0o755
                end
              in
              List.iter
                (fun (out, code) ->
                  mkdir_p (Filename.dirname out);
                  Out_channel.with_open_text out (fun oc -> output_string oc code);
                  print_endline ("wrote " ^ out))
                files))

(* A translated program, type-checked in the core: one line for each
   function, then a count. *)
let typecheck path =
  let read () = if path = "-" then CoreJson.of_string (In_channel.input_all stdin) else CoreJson.of_file path in
  match read () with
  | exception CoreJson.Malformed msg ->
      prerr_endline ("malformed core: " ^ msg);
      exit 1
  | prog ->
      let results = CoreCheck.program prog in
      let where (r : CoreCheck.result) =
        match r.src with Some s -> Printf.sprintf " (%s:%d)" s.file s.line | None -> ""
      in
      List.iter
        (fun (r : CoreCheck.result) ->
          match r.error with
          | None -> Printf.printf "ok     %s\n" r.name
          | Some msg -> Printf.printf "error  %s%s: %s\n" r.name (where r) msg)
        results;
      let bad = List.length (List.filter (fun (r : CoreCheck.result) -> r.error <> None) results) in
      Printf.printf "%d of %d functions type-check\n" (List.length results - bad) (List.length results);
      if bad > 0 then exit 1

let () =
  match Array.to_list Sys.argv with
  | _ :: "typecheck" :: path :: _ -> typecheck path
  | _ :: "core" :: path :: _ -> core path
  | _ :: "js" :: "--instrument" :: path :: _ -> js ~instrument:true path
  | _ :: "js" :: path :: _ -> js path
  | _ :: "emit" :: "--instrument" :: path :: _ -> emit ~instrument:true path
  | _ :: "emit" :: path :: _ -> emit path
  | _ :: "check" :: path :: _ -> check Parser.of_file path
  | _ :: "check-string" :: text :: _ -> check Parser.of_string text
  | _ :: "parse" :: path :: _ -> parse Ast.show_program Parser.of_file path
  | _ :: "parse-string" :: text :: _ -> parse Ast.show_program Parser.of_string text
  | _ -> usage ()
