(* One rewrite; that is the whole ppx.

   [let%k x = e and y = f]  ==>  [let x = Protodsl.Proto.Declare.k "x" e and y = ...] *)
open Ppxlib

let kinds =
  [ "pin"; "param"; "result"; "var"; "from_host"; "to_host"; "transaction"; "process"; "program"; "anchor"; "shared"; "acc"; "table" ]

let declare ~loc kind name e =
  let fn = Ast_builder.Default.evar ~loc ("Protodsl.Proto.Declare." ^ kind) in
  [%expr [%e fn] [%e Ast_builder.Default.estring ~loc name] [%e e]]

let name_of kind vb =
  match vb.pvb_pat.ppat_desc with
  | Ppat_var { txt; _ } -> txt
  | _ -> Location.raise_errorf ~loc:vb.pvb_loc "let%%%s needs a plain name: let%%%s x = ..." kind kind

let rule kind =
  Context_free.Rule.extension
    (Extension.V3.declare kind Extension.Context.structure_item
       Ast_pattern.(pstr (pstr_value __ __ ^:: nil))
       (fun ~ctxt rec_flag vbs ->
         let loc = Expansion_context.Extension.extension_point_loc ctxt in
         Ast_builder.Default.pstr_value ~loc rec_flag
           (List.map
              (fun vb ->
                let loc = vb.pvb_loc in
                { vb with pvb_expr = declare ~loc kind (name_of kind vb) vb.pvb_expr })
              vbs)))

let () = Driver.register_transformation "proto" ~rules:(List.map rule kinds)
