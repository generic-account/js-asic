(* Two rewrites; that is the whole ppx.

   [let%k x = e and y = f]  ==>  [let x = Protodsl.Proto.Declare.k "x" e and y = ...]
   ([let%process] also adds [: error Protodsl.Proto.process]: every protocol
   file declares its [type error], possibly empty: [type error = |].)

   [let%fields can = { id = bits 11; dlc = bits 4 }]  ==>
     [type can = { id : Protodsl.Proto.t; dlc : Protodsl.Proto.t }
      let can = Protodsl.Proto.Declare.fields (fun f -> { id = f "id" (bits 11); dlc = f "dlc" (bits 4) })] *)
open Ppxlib

let kinds =
  [ "pin"; "param"; "result"; "var"; "from_host"; "to_host"; "transaction"; "process"; "program" ]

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
                let e = declare ~loc kind (name_of kind vb) vb.pvb_expr in
                let e = if kind = "process" then [%expr ([%e e] : error Protodsl.Proto.process)] else e in
                { vb with pvb_expr = e })
              vbs)))

let fields =
  Context_free.Rule.extension
    (Extension.V3.declare "fields" Extension.Context.structure_item
       Ast_pattern.(pstr (pstr_value nonrecursive (__ ^:: nil) ^:: nil))
       (fun ~ctxt vb ->
         let loc = Expansion_context.Extension.extension_point_loc ctxt in
         let name = name_of "fields" vb in
         let labels =
           match vb.pvb_expr.pexp_desc with
           | Pexp_record (l, None) -> l
           | _ -> Location.raise_errorf ~loc "let%%fields %s = { a = bits 3; b = bits 8 }" name
         in
         let open Ast_builder.Default in
         let decl =
           List.map
             (fun ({ txt; loc }, _) ->
               let txt = match txt with Lident s -> s | _ -> Location.raise_errorf ~loc "plain field name" in
               label_declaration ~loc ~name:{ txt; loc } ~mutable_:Immutable
                 ~type_:[%type: Protodsl.Proto.t])
             labels
         in
         let typ = type_declaration ~loc ~name:{ txt = name; loc } ~params:[] ~cstrs:[] ~private_:Public
             ~manifest:None ~kind:(Ptype_record decl) in
         let build =
           pexp_record ~loc
             (List.map
                (fun ((lid : longident_loc), e) ->
                  (lid, [%expr f [%e estring ~loc (Longident.name lid.txt)] [%e e]]))
                labels)
             None
         in
         [%stri
           include struct
             [%%i pstr_type ~loc Recursive [ typ ]]
             let [%p pvar ~loc name] = Protodsl.Proto.Declare.fields (fun f -> [%e build])
           end]))

let () = Driver.register_transformation "proto" ~rules:(fields :: List.map rule kinds)
