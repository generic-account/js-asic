(* The core compiler's certificate (corec -cert DIR; for the validator,
   docs/arch.md section 6 W6): per instance, DIR/<board>.<instance>.ccert,
   the claimed correspondence between the core process and its ISA A code,
   and the window obligations (Core.Window) the validator proves the code
   meets. Only what the lowering already has; the validator trusts none of
   it beyond using it as the claim (a wrong home or address makes the
   proof fail, not pass).

     ccert 1                             (Core.version after it)
     instance <board> <instance> <process> <core version>
     w <addr> <hex>                      the program, ISA A words
     entry <transaction> <addr>          where each transaction starts
     block <label> <addr>                each block's first op (labels
                                         tr:<transaction> too)
     home <reg> r<k> | p<offset>         a reg's home: a register, or its
                                         page word (at every point)
     pin <pin> <port>                    the chip port a pin's statements use
     chan <channel> <index>              PUSH / POP channel numbers
     cent <k> <entry>                    core cond k is local entry <entry>
                                         (pseudo-port 24 + entry; its fields
                                         Cond_spec.of_mode of the cond)
     cond <entry> <a> <b> <lut> <mode> <thr> <ts>
                                         local entry <entry> as the image
                                         loads it (Barrel_layout.cond):
                                         sources p<port> e<entry> f<flag> z,
                                         mode 0 plain, 1 held, 3 count-to
     flag <reg> <k>                      soft flag k mirrors the Flag reg
     poly <index> <width> <poly>         CRC table entries
     table <table> c|p <offset>          a table: constant region (from
                                         Barrel_layout.table_base) or the page
     tdata <offset> <word>...            the constant region's words from
                                         <offset> (the image's, as LDX reads)
     boot <port> <mode> [<x> <v>]...     a load-time Config (Core.Load): the
                                         image's boot sets these idle bits
     stretch <port> <n>|any              a Clock_out port's stretch
     win <addr> <kind> ...               an obligation at the op at addr:
       start <port>                        an item from idle: its first level
                                           in Window.start ~now (now: the
                                           last blocking op's event)
       queue <port>                        (the same op) behind a running item:
                                           at its end, or on a Clock_out port
                                           with a stretch in Window.paused
       at <port>                           an item at the T the SETT before it
                                           set: exactly there (Window.at:
                                           Pkg.at_min..at_max, 5..4098 ahead)
       within <d>                          a WAIT's deadline: Window.within ~now d
       exact                               a WAIT's deadline: the T of its SETT
       chain                               a long deadline's step (T moved on
                                           by the ADDT before the loop)
       stamp                               TIME: a cycle >= now
     take <lag>                          Core.Window.take's lag at those slots
     abort <lag>                         Core.Window.abort's lag at those slots
                                         (the schedule check's longest IN)
     inv <addr> <slot> <lo> <hi>         a hint (Core_inv): at the op at addr
                                         the slot (r<k>: a register, T: the
                                         deadline after now) in lo..hi on
                                         every state the check reached
     dead <addr> <mask>                  a hint: the registers (bits 0..7), T
                                         (8) and the flags (9) no path from
                                         the op reads before writing
     slots <k>|none                      the schedule check's slots (none:
                                         no count passed; the image runs it
                                         UNCHECKED, Barrel.inst unchecked:
                                         a certifier refuses it)
     end *)
module B = Js_asic.Bisa
module L = Core_lower

let write ~dir ~board ~(instance : string) ~(process : string) ?slots ?take ?abort ?(inv = []) (pg : L.program) =
  (try Sys.mkdir dir 0o755 with Sys_error _ -> ());
  let f = Filename.concat dir (Printf.sprintf "%s.%s.ccert" board instance) in
  Out_channel.with_open_text f (fun oc ->
      let p fmt = Printf.fprintf oc fmt in
      p "ccert 1\n";
      p "instance %s %s %s %d\n" board instance process Jscore.Core.version;
      Array.iteri (fun a o -> p "w %d %08x\n" a (B.encode_a o)) pg.ops;
      List.iter (fun (t, a) -> p "entry %s %d\n" t a) pg.entries;
      List.iter (fun (l, a) -> p "block %s %d\n" l a) pg.labels;
      List.iter (fun (r, h) -> p "home %s %s\n" r (if h.[0] = 'r' then h else "p" ^ String.sub h 1 (String.length h - 2))) pg.homes;
      List.iter (fun (n, k) -> p "pin %s %d\n" n k) pg.pins;
      List.iter (fun (n, k) -> p "chan %s %d\n" n k) pg.chan_ix;
      List.iter (fun (k, j) -> p "cent %d %d\n" k j) pg.cents;
      let csrc = function Jscompile.Barrel_layout.Cpin k -> Printf.sprintf "p%d" k | Cent j -> Printf.sprintf "e%d" j | Cflag j -> Printf.sprintf "f%d" j | Czero -> "z" in
      List.iteri
        (fun j (c : Jscompile.Barrel_layout.cond) ->
          p "cond %d %s %s %d %d %d %d\n" j (csrc c.a) (csrc c.b) c.lut (if c.held then 1 else if c.count_to then 3 else 0) c.thr c.ts)
        pg.result.layout.conds;
      List.iter (fun (n, j) -> p "flag %s %d\n" n j) pg.flag_ix;
      List.iteri (fun i (w, q) -> p "poly %d %d %d\n" i w q) pg.result.polys;
      List.iter (fun (n, t) -> match t with `Const o -> p "table %s c %d\n" n o | `Page o -> p "table %s p %d\n" n o) pg.table_at;
      List.iter (fun (o, ws) -> p "tdata %d%s\n" o (String.concat "" (List.map (Printf.sprintf " %d") ws))) pg.result.layout.tables;
      List.iter (fun (k, m, x) -> p "boot %d %d%s\n" k m (String.concat "" (List.map (fun (a, v) -> Printf.sprintf " %d %d" a v) x))) pg.result.layout.boot;
      List.iter (fun (k, st) -> p "stretch %d %s\n" k (match st with Some n -> string_of_int n | None -> "any")) pg.stretch;
      let ops = pg.ops in
      let prev a = if a > 0 then Some ops.(a - 1) else None in
      Array.iteri
        (fun a o ->
          match o with
          | B.Out { p = k; _ } | B.Drv { p = k; _ } when not (B.is_cond_port k) -> (
              match prev a with
              | Some (B.At { p = q }) when q = k -> p "win %d at %d\n" a k
              | _ -> p "win %d start %d\nwin %d queue %d\n" a k a k)
          | B.Wait { src0; src1; _ } when src0 = B.src_t || src1 = B.src_t -> (
              match prev a with
              | Some (B.Addt { b = I d; base = 1 }) -> p "win %d within %d\n" a d
              | Some (B.Sett _) -> p "win %d exact\n" a
              | _ -> p "win %d chain\n" a)
          | B.Time _ -> p "win %d stamp\n" a
          | _ -> ())
        ops;
      p "slots %s\n" (match slots with Some k -> string_of_int k | None -> "none");
      (match take with Some l -> p "take %d\n" l | None -> ());
      (match abort with Some l -> p "abort %d\n" l | None -> ());
      List.iter (fun (h : Core_inv.hint) -> p "inv %d %s %d %d\n" h.pc h.slot h.lo h.hi) inv;
      if inv <> [] then (
        let tf = Core_inv.dead_tf pg in
        let r = Core_inv.dead pg in
        let pcs = List.sort_uniq compare (List.map fst r @ List.map fst tf) in
        List.iter (fun a -> p "dead %d %d\n" a (Option.value ~default:0 (List.assoc_opt a r) lor (Option.value ~default:0 (List.assoc_opt a tf) lsl 8))) pcs);
      p "end\n");
  f
