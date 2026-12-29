# PDN for the TT ihp-sg13cmos5l tile with IHP SRAM macros (LibreLane PDN_CFG).
#
# LibreLane's default single-layer grid (pdn_cfg.tcl: Metal4 straps, Metal1
# rails; TT reserves TopMetal1 for the chip), plus a hookup per SRAM: the
# macros' power pins are Metal4 columns (VSS! full height, VDD! from the
# bottom edge, VDDARRAY! from the top edge) under Metal3/Metal4 obstructions,
# so no strap can cross them. Instead, in the halo below and above each
# macro: a Metal4 stub on every pin column that reaches that edge, and two
# Metal3 bars (VPWR, VGND) along the edge that run past the macro's halo on
# both sides, across the core's Metal4 straps. pdngen puts the Via3s where
# stubs and straps cross a bar of their net.
#
# Needs: the macro placed (MACROS), R0 or MX orientation, a vertical halo of
# at least [expr $bar_far] um (FP_MACRO_VERTICAL_HALO: rows cut there), and
# PDN_MACRO_CONNECTIONS for its pins (the stubs take their nets from it).
# Several macros (the barrel chip, src/config.json: prog_sram and
# data_sram) each get their own hookup; their bars must not reach each
# other (checked below: more than 2 * (PDN_VPITCH + 10) um apart in x, or
# clear of each other's bands in y).
# Leave no narrow sliver of rows (one strap pair wide) between a macro's
# halo and the core edge: the bars block that strap's Via3s and pdngen
# fails with PDN-0179. Either reach the core edge with the halo or leave
# more than one strap pitch. (Checked in OpenROAD with config.json's
# placements: pdngen clean, check_power_grid VPWR/VGND all connected.)

source $::env(SCRIPTS_DIR)/openroad/common/set_global_connections.tcl
set_global_connections

set_voltage_domain -name CORE -power $::env(VDD_NET) -ground $::env(GND_NET)

set arg_list [list]
if { $::env(PDN_ENABLE_PINS) } {
    lappend arg_list -pins "$::env(PDN_VERTICAL_LAYER)"
}
define_pdn_grid \
    -name stdcell_grid \
    -starts_with POWER \
    -voltage_domain CORE \
    {*}$arg_list

set arg_list [list]
append_if_equals arg_list PDN_EXTEND_TO "core_ring" -extend_to_core_ring
append_if_equals arg_list PDN_EXTEND_TO "boundary" -extend_to_boundary
add_pdn_stripe \
    -grid stdcell_grid \
    -layer $::env(PDN_VERTICAL_LAYER) \
    -width $::env(PDN_VWIDTH) \
    -pitch $::env(PDN_VPITCH) \
    -offset $::env(PDN_VOFFSET) \
    -spacing $::env(PDN_VSPACING) \
    -starts_with POWER \
    {*}$arg_list

if { $::env(PDN_ENABLE_RAILS) == 1 } {
    add_pdn_stripe \
        -grid stdcell_grid \
        -layer $::env(PDN_RAIL_LAYER) \
        -width $::env(PDN_RAIL_WIDTH) \
        -followpins
    add_pdn_connect \
        -grid stdcell_grid \
        -layers "$::env(PDN_RAIL_LAYER) $::env(PDN_VERTICAL_LAYER)"
}

# ---------------------------------------------------------------- SRAM hookup
# distances from the macro's edge (um): bar nearest the macro, its width,
# the gap to the second bar, and how far past the halo the bars run
set bar_near 1.5
set bar_width 3.0
set bar_gap 1.0
# stubs run this far into the pin they extend (same net, same metal)
set stub_in 0.5
set bar_far [expr {$bar_near + 2 * $bar_width + $bar_gap}]
set bar_reach [expr {$::env(PDN_VPITCH) + 10.0}]

set block [ord::get_db_block]
set tech [ord::get_db_tech]
set m3 [$tech findLayer Metal3]
set m4 [$tech findLayer Metal4]
set dbu [$tech getDbUnitsPerMicron]
set core [$block getCoreArea]

proc um {x} { return [expr {int(round($x * $::dbu))}] }

proc sram_wire {net layer x1 y1 x2 y2} {
    set sw [lindex [$net getSWires] 0]
    if { $sw == "" } {
        set sw [odb::dbSWire_create $net ROUTED]
    }
    odb::dbSBox_create $sw $layer $x1 $y1 $x2 $y2 STRIPE
}

set hooked 0
foreach inst [$block getInsts] {
    set master [$inst getMaster]
    if { ![string match "RM_IHPSG13_*" [$master getName]] } { continue }
    set orient [$inst getOrient]
    if { $orient != "R0" && $orient != "MY" } {
        puts stderr "\[ERROR\] pdn_cfg: [$inst getName] must be placed N (R0) or FN (MY), not $orient"
        exit 1
    }
    set bb [$inst getBBox]
    set xl [$bb xMin]; set yb [$bb yMin]; set xr [$bb xMax]; set yt [$bb yMax]
    # bars: below (yb) and above (yt); the far one VPWR, the near one VGND
    set bx1 [expr {max([$core xMin], $xl - [um $bar_reach])}]
    set bx2 [expr {min([$core xMax], $xr + [um $bar_reach])}]
    set near [um $bar_near]; set w [um $bar_width]; set far [um $bar_far]; set in [um $stub_in]
    # with several macros: no bar band (yb - far .. yb, yt .. yt + far, from
    # bx1 to bx2) may reach another macro or its bands (a short of VPWR and
    # VGND bars at different heights): place them further apart
    foreach other [$block getInsts] {
        if { $other == $inst || ![string match "RM_IHPSG13_*" [[$other getMaster] getName]] } { continue }
        set ob [$other getBBox]
        foreach {y1 y2} [list [expr {$yb - $far}] $yb $yt [expr {$yt + $far}]] {
            if { $bx1 < [$ob xMax] && $bx2 > [$ob xMin] && $y1 < [$ob yMax] + $far && $y2 > [$ob yMin] - $far } {
                puts stderr "\[ERROR\] pdn_cfg: the power hookup of [$inst getName] runs into [$other getName]; move them apart"
                exit 1
            }
        }
    }
    set nets [dict create]
    foreach it [$inst getITerms] {
        set net [$it getNet]
        if { $net == "NULL" || ![$net isSpecial] } { continue }
        set sig [$net getSigType]
        if { $sig != "POWER" && $sig != "GROUND" } { continue }
        dict set nets $sig $net
        foreach mpin [[$it getMTerm] getMPins] {
            foreach box [$mpin getGeometry] {
                if { [$box getTechLayer] != $m4 } { continue }
                # the column in the die (R0, or MY: mirrored in x)
                if { $orient == "R0" } {
                    set cx1 [expr {$xl + [$box xMin]}]; set cx2 [expr {$xl + [$box xMax]}]
                } else {
                    set cx1 [expr {$xr - [$box xMax]}]; set cx2 [expr {$xr - [$box xMin]}]
                }
                set cy1 [expr {$yb + [$box yMin]}]; set cy2 [expr {$yb + [$box yMax]}]
                # a stub from each edge the column reaches, to its bar
                set reach [expr {$sig == "POWER" ? $far : $near + $w}]
                if { $cy1 == $yb } {
                    sram_wire $net $m4 $cx1 [expr {$yb - $reach}] $cx2 [expr {$yb + $in}]
                }
                if { $cy2 == $yt } {
                    sram_wire $net $m4 $cx1 [expr {$yt - $in}] $cx2 [expr {$yt + $reach}]
                }
            }
        }
    }
    if { ![dict exists $nets POWER] || ![dict exists $nets GROUND] } {
        puts stderr "\[ERROR\] pdn_cfg: [$inst getName] has no power or ground net (PDN_MACRO_CONNECTIONS)"
        exit 1
    }
    set vpwr [dict get $nets POWER]; set vgnd [dict get $nets GROUND]
    sram_wire $vgnd $m3 $bx1 [expr {$yb - $near - $w}] $bx2 [expr {$yb - $near}]
    sram_wire $vpwr $m3 $bx1 [expr {$yb - $far}] $bx2 [expr {$yb - $far + $w}]
    sram_wire $vgnd $m3 $bx1 [expr {$yt + $near}] $bx2 [expr {$yt + $near + $w}]
    sram_wire $vpwr $m3 $bx1 [expr {$yt + $far - $w}] $bx2 [expr {$yt + $far}]
    incr hooked
}
puts "\[INFO\] pdn_cfg: SRAM hookup for $hooked macro(s)"

if { $hooked > 0 } {
    # the stubs and bars above, as a grid pdngen connects (Via3s)
    define_pdn_grid -name sram_hookup -existing
    add_pdn_connect -grid sram_hookup -layers "Metal3 Metal4"
    add_pdn_connect -grid stdcell_grid -layers "Metal3 Metal4"
}

# ---------------------------------------------------------------- TT power pins
# The TT precheck (tt-support-tools precheck/pin_check.py) wants every VPWR/VGND
# pin shape to run from the bottom to the top edge of the tile (within 10 um).
# The core straps that a macro cuts are shorter: they stay in the grid (the
# Metal1 rails tie them to the full straps) but must not be pins. pdngen makes
# the pins after this file is read, so the trim runs in write_views, which
# LibreLane's pdn.tcl calls right after pdngen. pdngen puts all straps of a net
# in one bpin, so the bpins are rebuilt with one full-height box each.
if { ![llength [info commands _pdn_cfg_write_views]] } {
    rename write_views _pdn_cfg_write_views
    proc write_views {args} {
        set block [ord::get_db_block]
        set die [$block getDieArea]
        set lim [expr {int(10.0 * [[ord::get_db_tech] getDbUnitsPerMicron])}]
        set cut 0
        set kept 0
        foreach bt [$block getBTerms] {
            set sig [$bt getSigType]
            if { $sig != "POWER" && $sig != "GROUND" } { continue }
            set full [list]
            foreach bp [$bt getBPins] {
                set st [$bp getPlacementStatus]
                foreach box [$bp getBoxes] {
                    if { [$box yMin] - [$die yMin] <= $lim && [$die yMax] - [$box yMax] <= $lim } {
                        lappend full [list [$box getTechLayer] [$box xMin] [$box yMin] [$box xMax] [$box yMax] $st]
                        incr kept
                    } else {
                        incr cut
                    }
                }
                odb::dbBPin_destroy $bp
            }
            foreach f $full {
                lassign $f layer x1 y1 x2 y2 st
                set bp [odb::dbBPin_create $bt]
                odb::dbBox_create $bp $layer $x1 $y1 $x2 $y2
                $bp setPlacementStatus $st
            }
        }
        puts "\[INFO\] pdn_cfg: power pins: kept $kept full-height shapes, removed $cut cut by macros"
        _pdn_cfg_write_views {*}$args
    }
}
