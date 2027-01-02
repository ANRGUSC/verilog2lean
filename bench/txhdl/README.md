# TxHDL native Lean versus Verilog2Lean

Both routes call the same upstream Rust example's `lowered` function in the same release executable. Native calls TxHDL's Lean writer. RTL calls its Verilog writer and runs the stock Verilog2Lean CLI with native Yosys. No generated model is edited.

## Scope

Each pair checks the same observation with reset deasserted. N and X in [proofs](proofs) denote native and RTL respectively. The RTL proofs use the reference Netlist semantics. Lean checks each circuit reduction before simplification. The register and port IDs are specific to these pinned tools and must be inspected in the JSON if changing versions.

| Upstream example | Matched obligation |
|---|---|
| ex_cheat | Enabled increment modulo eight from every 3-bit state |
| ex_blinky (Board) | At 99,999,999 the next count is zero, one concrete boundary case |
| ex_arith | From initial state, low eight product bits for all 65,536 operand pairs |
| ex_alu | With zero inputs, the output before the edge equals the arbitrary 32-bit result register |

The ALU observation checks register visibility only. An exploratory RTL ADD reduction failed with `rfl` and a longer attempt was interrupted. Neither is counted as a matched ADD result. Arithmetic uses `--nondet` because Verilog remainder by zero is unspecified. The fresh input is held at zero and the product specification does not mention remainder. These proofs do not establish general equivalence or validate either source translation.

## Measurements

One discarded warm-up and three measured runs per pair, serial, alternating route order. [Raw data](results.csv) includes model hashes. Every stage starts a fresh process. Emit includes constructing the lowered unit and writing files, plus Python, Yosys and metadata on the RTL path. Build elaborates the generated Lean source to an olean including any embedded checks. Proof checks a separate module importing that olean, including Lean startup and imports. Bytes count unmodified Lean source only. Dependencies, Rust compilation and shared library builds are excluded.

Each column is a median. Total uses per-trial sums. Linux wait4 reports peak resident memory for the largest individual process, including waited-for children, without summing simultaneous processes. RTL translation uses the larger peak of its two commands. The shared Linux host had variable scheduling delays. Short proofs are particularly sensitive to startup costs. Treat these as small-design CLI measurements.

| Design | Route | Bytes | Emit ms | Build ms | Proof ms | Total ms | Emit MiB | Build MiB | Proof MiB |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|
| counter | native | 1526 | 2.0 | 634.7 | 432.9 | 1206.5 | 1.6 | 486.1 | 460.3 |
| counter | rtl | 1046 | 128.9 | 780.8 | 414.0 | 1274.6 | 14.8 | 514.1 | 500.8 |
| blinky | native | 1637 | 3.6 | 492.4 | 564.4 | 1058.7 | 1.6 | 484.0 | 462.2 |
| blinky | rtl | 1208 | 139.0 | 425.5 | 405.6 | 970.1 | 14.9 | 514.5 | 499.8 |
| arith | native | 2056 | 2.1 | 893.7 | 318.3 | 1214.1 | 1.6 | 488.3 | 462.4 |
| arith | rtl | 1764 | 149.9 | 466.7 | 419.2 | 995.3 | 14.8 | 516.4 | 500.9 |
| alu | native | 2655 | 1.9 | 578.0 | 322.1 | 902.5 | 1.6 | 488.6 | 460.2 |
| alu | rtl | 6417 | 329.2 | 526.1 | 436.8 | 1422.4 | 15.5 | 522.9 | 502.9 |

## Reproduce

Use Linux x86-64, Rust 1.100.1, Python 3.12.16, Yosys 0.52 (Debian 0.52-2) and Lean 4.36.0 for both. This is TxHDL's Lean version. Verilog2Lean normally pins 4.35.0. Use a fresh checkout with Lean 4.36.0 on PATH or set the elan override below. The shared library built successfully without source changes. The Cargo manifests wrap the upstream Bazel sources.

```sh
# From the repository root
export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
export YOSYS="$(command -v yosys)"
lake build Verilog2Lean
cd bench/txhdl
mkdir upstream
curl -fsSL https://codeload.github.com/filmil/hdl-txhdl/tar.gz/1bbeb9ee708d39b7ccc48073b79b0fd54c7df261 | tar xz -C upstream --strip-components=1
cargo build --locked --release
cc -O2 -Wall measure.c -o target/measure
python3 run.py > results.csv
python3 summary.py
```
