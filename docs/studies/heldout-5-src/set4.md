# Held-out set 4 on the core (R5)

Set 4's 16 protocols (old sources and results: docs/studies/heldout-4-src,
docs/studies/heldout-4.md) ported to the core: one board each in
dsl/core/boards/heldout/NAME.ml, registered in heldout4.ml under the old
process names and host names; the probe line in probe/list4.txt.

How the figures were made (CHIP_PKG=R5, branch r5-w9-s4):
- core stmts / words / slots: `h3build/NAME/i/main.exe -core` (corerep).
  "checked" = Core_time's schedule check passed at that many slots;
  UNCHECKED = it found no slot count (the reason is its first miss at 8
  slots). The check ran with CT_BUDGET=20000 states (the default is
  100 000; a "state budget" verdict may pass at the default, see C3).
- Core_interp: `h3build/NAME/i/main.exe` (the bench's own checks on the
  core interpreter: "NAME: k failures"). [short] = the bench's
  H4_SHORT / E2E_OUT form (the full one runs past 20 minutes there).
- RTL e2e: not run locally (each is over the 3-minute local budget):
  "GCE run" with the cap from list4.txt.
- OLD: heldout-4.md's row (dsl-v4, package C): expressible, words (the
  checker's estimate / the compiled barrel-a count), slots, e2e.

## Table

TABLE

## Gaps by layer

GAPS

## Library functions added (set 4 sections at the end of the file)

| name | file | what | users |
|---|---|---|---|
| `segs pn l` | dsl/core/lib_misc.ml | the Puts of one symbol's segments (each length 1..65535, core.ml's exact Seg) | hdq, irda, sirc, x10 (through seg_bits) |
| `seg_bits ?msb ~pre pn ~v ~cnt n ~zero ~one` | dsl/core/lib_misc.ml | a pulse alphabet: the blocks sending the low n bits of a register, each bit a list of segments | irda (tx), hdq, sirc, x10 |
| `sent pn level` | dsl/core/lib_misc.ml | wait until a port's items have ended (the double Taken: Put returns at the command stage) | hdq, iso7816, dpaux, pocsag, loconet, bacnet, peci |
| `soft_char ~name ~pin ~fall ~t ~w ~n ~bit ~bits` | dsl/core/lib_misc.ml | a character read without a port (Pin at each bit's middle, At_t steps of <= 30 000 from the start fall's stamp) | hart_rx, loconet_rx |

## ISA evidence (corerep "ops" and "candidates", per instance)

```
OPS
```
