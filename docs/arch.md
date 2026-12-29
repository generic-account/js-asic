# The architecture (r5, phase 1)

The chip runs protocol programs written in a small core (section 2). The
core's semantics is the hardware's own contract: a thread's statements in
zero time, plus the port's contract, plus the condition entry's, plus
FIFOs. So the reference interpreter, the certifying validator and the
hardware proofs share one definition of each part, and the compiler's only
freedom is where a window allows it (section 2.4).

Base: dsl-v4 f89b719 + r4-dslcore + r4-coder2 + r4-fit (22bd017). Target:
package C (4 threads, 6 ports, any-pin mux, 1P data SRAM, 8 slot entries,
issue variant C, up to 1 issue a cycle). Prototype: dsl/core (core,
interpreter), compile/core (compiler), hw/coder + tport (coder bank).

## 0. Answer

@@ANSWER@@

## 1. Principle: the core is the machine's contract

| layer | one executable definition | instantiated as |
|---|---|---|
| expression | `Core_eval.Make (Comb.S)` (ALU ops: `Bisa_sem`) | interpreter (Bits), validator (Smt_comb), lowering's folding |
| port (a pin under a coder) | `Port_spec.Make (Comb.S)`: tport's contract as a pure next-state function; the cell step is `Linecoder.Step` | interpreter (Bits), tport's ghost (Signal: the RTL refines it, SBY), validator (Smt_comb) |
| condition entry | `Cond_spec.Make (Comb.S)` | the same three |
| thread | the core statements (`Core_interp`) | the interpreter; the validator's IR side |
| ISA | `Bisa_sem.Make` / `Bisa_step.Make` (exists) | barrel RTL proof (formal-isa), ISA interpreter, validator's ISA side |
| timing freedom | `Core.Window` | interpreter (earliest point), validator (proves inside), e2e comparator (checks the RTL inside) |

What this removes from the verification stack:
- the interpreter's own timing language (Cost, run rules, pin-time
  rules, Timing.* readers): the port spec is the timing;
- the validator's port model (certify.md section 4): it runs the same
  `Port_spec` symbolically, so it proves only the thread side (the ISA
  path issues each port command inside its window);
- tport_props' hand-written ghost: the ghost is `Port_spec` over Signal;
- the comparator's tolerances as semantics: the RTL is compared with an
  interpreter of the same port contract, so the only slack left is the
  Window (start latency, deadlines, clock stretch).

Fuzzing then targets only the trusted base: the port spec vs the RTL
(formal covers it; fuzz as a smoke check), the ISA, the validator.

## 2. The core

`dsl/core/core.ml` (types and the semantics text), version 1.

@@CORE@@

## 3. Hardware primitives

@@HW@@

## 4. Held items and removals, decided

@@DECIDED@@

## 5. Prototype: measured

@@MEASURED@@

## 6. Migration plan

@@PLAN@@

## 7. Owner decisions

@@OWNER@@
