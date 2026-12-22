# Four-state expression semantics

[Logic.lean](../Verilog2Lean/Logic.lean) defines an executable interpretation of
the width-indexed `Circuit.Expr` language. A `Word w` contains two `BitVec w`
planes. At each position, a clear mask selects ordinary data. A set mask
encodes X for data 0 or Z for data 1. Signal positions start at the LSB.

| Construct | Semantics |
|---|---|
| Bitwise inversion, AND, OR and XOR | Masked vector operations. A controlling 0 dominates AND and a controlling 1 dominates OR. Inversion of Z produces X. |
| Integral conditional | A known selector picks one operand. An ambiguous selector keeps matching 0s and matching 1s, with X elsewhere, including two Zs. |
| Procedural branch | Only definite true selects the true branch for a one-bit condition. |
| Addition, subtraction, multiplication, division, remainder | Any masked operand bit makes the entire result X. Division by a known zero follows the total two-state operator. The importer places a choice in front of it. |
| Shifts | An unknown shift amount produces X. For a known amount both planes shift, with sign replication for arithmetic right shift. |
| Logical equality | A mismatch between known bits forces false. Remaining ambiguity produces X. Case equality compares both planes exactly. |
| Signed and unsigned ordering | A masked operand yields X. |
| Part-select and concatenation | Copy both planes. Out-of-range part-select positions become X individually. |
| Wire resolution | Equal-strength ordinary wire drivers combine bitwise. Z is neutral, disagreement is X. |

The scalar rules follow the integral fragment in
[IEEE 1800-2017](https://doi.org/10.1109/IEEESTD.2018.8299595),
especially §11.4 and Table 11-20. Compare
[IEEE 1364-2005](https://doi.org/10.1109/IEEESTD.2006.99495),
§5.1 and §11.4.1. The definitions are hand-written interpretations.
Equivalence to the full language standard is open.

## Checked statements

The `Word.*_bit` theorems connect the masked bitwise operators and
ambiguous-select merge to independent scalar truth tables at every bit
of every width. `Word.slice_bit` proves the individual out-of-bounds rule.
`Bit.resolve_comm`, `Bit.resolve_assoc` and `Bit.wire_append` justify grouping
equal-strength drivers. These statements allow X and Z.

`eval_known` and `compiled_known` apply to every expression in the IR when
the environment contains only 0 and 1 and all slices are in bounds. Under
these hypotheses the four-state result is exactly the two-state result
with a clear mask. The generated code must establish the hypotheses to
use this bridge. For example, eliminating double inversion can change
the value of a Z input, even when all slices are legal.

`trace_known` extends this result to entire validated netlists. First,
`checked_range` derives all slice bounds from the executable validator.
`wires_known` then proves compatibility through every gate in order and
`tick_known` handles snapshot register updates and sampled outputs. Induction
on the cycle number proves that all state banks and pre-edge outputs of
the four-state netlist match compiled execution when the initial state
and all inputs are known. The validator premise is a Lean proposition.
A successful external simulation does not establish it.

## Nonblocking assignments

`NBA.commit` evaluates each enabled dynamic address and right-hand side
on the pre-edge snapshot. It then commits updates in source order.
A disabled assignment yields no write. `last_writer` proves the final
value at any address equals the last enabled assignment there, falling
back to the prior value. `disjoint_comm` proves order independence for
blocks whose sets of enabled destinations do not overlap.
`commit_known` lifts two-state schedules given per-assignment
correspondence, including addresses and enable decisions. `swap` checks
that two assignments exchange arbitrary register values simultaneously.

The scope is one ordered batch with no intervening blocking updates,
intra-assignment delays or timing controls. Competing writers in
different processes require a separate race analysis. There is no
strength lattice, charge storage, switch simulation, full event-region
scheduler or proof that a synthesis pass preserves source-level X/Z
behavior. The two-state frontend's explicit choices are a separate
model and cannot automatically discharge these obligations.

Run `lake build Verilog2Lean.Logic` to check the library.
