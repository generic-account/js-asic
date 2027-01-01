(* A lowered process (the core compiler's output, core_lower.ml): its
   code with label targets (Barrel_code), its entries, the counts the
   image builder and corec report, the layout of its data page, tables,
   condition entries and pins (Barrel_layout). *)
type result = {
  code : Barrel_code.ins list;
  entries : (string * int) list;
  ports : int; (* one per pin used, clock pins included *)
  nets : int; (* chip nets: clock pins followed, rx pins read by a tx port *)
  clocks : int;
  watches : int; (* condition entries *)
  lows : int; (* of those, with a counter or a net: entries 0-3 *)
  sflags : int;
  ons : int;
  page : int; (* data page words *)
  tables : int;
  polys : (int * int) list;
  promoted : int;
  layout : Barrel_layout.t; (* for the image (barrel_image.ml) *)
}
