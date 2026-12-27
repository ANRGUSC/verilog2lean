# What does PicoRV32 actually store?

The C function computes the larger of two unsigned words. Its linked RISC-V
implementation branches over a move when the first argument is larger.
A five-instruction boot ROM loads both words and clears the return address.
On return, a store at PC zero makes the answer visible on the memory bus.

[Replay.execution](Check.lean) proves that the final success signal is true
and the 32 bits latched from the first accepted store give a correct result
for RV2Lean's byte interpreter. The theorem ranges over all **2⁶⁴ input pairs**,
arbitrary assignments to the other modeled input bits, and an arbitrary
RV2Lean calling context. It needs no assumption that the processor retires
instructions or eventually returns.

## Reproduce from a fresh checkout

Use Linux with Bash, Git, curl, Python 3.11+, Yosys 0.52 and Lean 4.35.0.
On Debian 13 the following commands install the prerequisites and run the
demo from the repository root. Run the package installation as root.

```sh
apt-get update
apt-get install -y --no-install-recommends ca-certificates curl git python3 yosys elan zstd build-essential
elan toolchain install "$(cat lean-toolchain)"
bash examples/picorv32/run.sh
```

The runner prints a new directory under `build/`. Its `proof/` directory
contains the ROM, AIG, shared proof terms, synthesis log and Lean output.
A passing run ends with `PASS: Replay.execution and all nine supporting axiom reports checked`.
The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
No external SAT solver or native decision axiom supplies the result.

## Follow one execution

| PC | Instruction word | Effect |
| --- | --- | --- |
| 0x80010000 | 00a5e463 | Branch to the return if y < x |
| 0x80010004 | 00058513 | Copy y to a0 |
| 0x80010008 | 00008067 | Return to the instruction at zero |

For (3, 7), the move executes and the bus receives 7. For (7, 3), the
branch skips the move and the bus again receives 7. Equality follows the
move path. [Max.lean](Max.lean) proves the two paths, boot arithmetic and
exact instruction words against the [linked image](https://github.com/ANRGUSC/rv2lean/blob/7a768c70f75a0354bc3080c6c80416d527bc37f6/Generated/CBigger.lean).

1. [The harness](harness.py) drives the pinned core with reset, an always-ready
   memory during execution, inactive interrupts and a ROM made from the ELF.
   The monitor checks retirement order, operand values, control flow, faults
   and the first full-word result store. A separate latch records its data.
2. [Yosys](export.ys) exports an AND-inverter graph. [The generator](generate.py)
   unrolls 47 transitions from the initial state and proposes shared Boolean
   proofs using decision diagrams. Unspecified bits have independent inputs.
   [A second traversal](audit.py) compares structural hashes for the 33
   unmodified output expressions before simplification.
3. [Base](Base.lean) proves the Boolean rules. [Replay](Replay.lean) submits
   the proof terms to Lean's kernel. [Compare](Compare.lean) connects the
   captured word to the unsigned comparison and the RV2Lean specification.

## Proof boundary

The kernel starts at the generated Boolean expressions for this specific
processor, ROM and monitor. The Verilog frontend, Yosys synthesis, ELF reader,
harness construction and AIG import and unrolling remain trusted. The second
traversal is an independent engineering check. The proof does not cover C
compiler correctness, arbitrary software, memory stalls, other processor
configurations or execution after the first store.

[run.sh](run.sh) fetches [PicoRV32](https://github.com/YosysHQ/picorv32/tree/ef203c2b0a3fb793280f5114941416c425c5b461)
and [RV2Lean](https://github.com/ANRGUSC/rv2lean/tree/7a768c70f75a0354bc3080c6c80416d527bc37f6).
The harness checks SHA-256 hashes of the RTL and ELF before use.
The demo carries its [MIT notice](LICENSE). The downloaded projects retain
their own licenses and copyright notices.

## Wiring and known-input traces

Run `python3 examples/picorv32/certificates.py` from the repository root with the
same prerequisites. The script verifies the pinned RTL digest and checks six
processor configurations and seven submodules. Lean checks wiring and agreement
between the compiled circuit and the four-state interpreter on known inputs.
The IMC and RVFI cases also check register bindings. These checks complement
the program proof above. The generated models, certificates and logs stay in
a fresh directory under `build/`.
