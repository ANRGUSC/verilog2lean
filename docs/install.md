# Install

<!-- PENDING(release): remove this paragraph when version 0.1.0 is published. -->
Version 0.1.0 is not published yet. Until then the address in step 2 does not work. Install [from a checkout](#from-a-checkout).

There are two parts. The Python commands read your Verilog and search for proofs. The Lean library holds the
theorems that the proofs use. Both come from one package.

| Program | Needed for |
| --- | --- |
| Python 3.11 or later | everything |
| Yosys 0.52 or later | reading Verilog |
| Lean 4.35.0, installed with elan | checking proofs. It includes the SAT solver CaDiCaL. |
| YoWASP Yosys, optional | the slang front end, which reads more SystemVerilog. It also serves as the only Yosys. |
| Icarus Verilog, optional | replaying a counterexample on your source |

## 1. Install the programs

### Debian 13

```sh
sudo apt-get update
sudo apt-get install -y python3 python3-venv elan zstd yosys iverilog
elan toolchain install leanprover/lean4:v4.35.0
```

### Ubuntu 24.04

The Yosys package of Ubuntu 24.04 is version 0.33, and versions before 0.52 are not tested. So do not install it for this tool. Step 2
installs a newer one from PyPI, and the commands choose it by themselves. If an old Yosys is there already, it does no harm.

```sh
sudo apt-get update
sudo apt-get install -y python3 python3-venv elan zstd iverilog
elan toolchain install leanprover/lean4:v4.35.0
```

### macOS

This route uses [Homebrew](https://brew.sh). It is tested less than Linux: CI runs the first and the third tutorial there.

```sh
brew install python elan-init icarus-verilog
elan toolchain install leanprover/lean4:v4.35.0
```

## 2. Install verilog2lean

```sh
python3 -m venv ~/verilog2lean
. ~/verilog2lean/bin/activate
pip install "verilog2lean[slang] @ https://github.com/ANRGUSC/verilog2lean/releases/download/v0.1.0/verilog2lean-0.1.0-py3-none-any.whl"
```

Leave out `[slang]` if you have a new Yosys and do not want the slang front end. Then nothing else is installed from PyPI.
In a new terminal, run the second line again.

The next command compiles the Lean library, once for each version. It takes about a minute.

```sh
verilog2lean setup
verilog2lean doctor
```

`doctor` looks for every program and says what to do about a missing one. It should end like this:

```text
...
Everything that is needed is there.
```

Now try [the first tutorial](tutorials/1-counter.md).

## In a Lake project of your own

This is for people who want to use the generated theorems in further Lean proofs. Lake, the build tool of Lean,
then compiles the library, and you need no `verilog2lean setup`. Use the same Lean version, and the same release for the library
and for the Python package.

Save this as `lakefile.toml` in an empty directory.

<!-- file: lakefile.toml -->
```toml
name = "mychip"
defaultTargets = ["MyChip"]

[[require]]
name = "verilog2lean"
git = "https://github.com/ANRGUSC/verilog2lean"
rev = "v0.1.0"

[[lean_lib]]
name = "MyChip"
```

Save your design as `rtl/counter.sv`.

<!-- file: rtl/counter.sv -->
```systemverilog
module counter (
    input  logic clk, rst, en,
    output logic [7:0] count
);
    always_ff @(posedge clk)
        if (rst) count <= 0;
        else if (en) count <= count == 11 ? 0 : count + 1;
endmodule
```

Fetch and compile the library, and generate a proof inside your project.

```sh
echo "leanprover/lean4:v4.35.0" > lean-toolchain
lake update
lake build Verilog2Lean
verilog2lean rtl/counter.sv --top counter --out MyChip/Counter.lean
verilog2lean prove MyChip/Counter.lean --out MyChip/CounterProof.lean
```

The commands notice the project and use its library. Now save this as `MyChip.lean`. It proves a new
theorem from the generated one.

<!-- file: MyChip.lean -->
```lean
import MyChip.CounterProof
open Verilog2Lean.Circuit

/-- After a reset, the upper four bits of the counter stay 0. -/
theorem upper_bits (s : Env) (u : Nat → Env) (h : u 0 1 2 = 1) (t : Nat) :
    Generated.design.compiledStateAt s u (t+1) 8 4 < 16 := by
  have bound := Generated.property_1_always s u h t
  bv_omega
```

```sh
lake build
```

<!-- numbers may differ -->
```text
...
Build completed successfully (8 jobs).
```

Every generated file uses the namespace `Generated`. So one Lean file can import only one of them.

## From a checkout

```sh
git clone https://github.com/ANRGUSC/verilog2lean
cd verilog2lean
lake build
python3 -m venv .venv
. .venv/bin/activate
pip install ".[slang]"
verilog2lean doctor
```

```text
...
Everything that is needed is there.
```

Without the last three steps you can also run `python3 -m verilog2lean` and `python3 -m verilog2lean.NAME` in the checkout. The [VHDL front end](../vhdl/),
the [sampled assertions](../properties/) and the [source reader](../source/) work only there.

## How the commands find the library

They take the first compiled library in this list:

1. below the directory in the variable `VERILOG2LEAN_LIBRARY`,
2. in the Lake project around the current directory,
3. in the checkout that holds the Python code,
4. in `~/.cache/verilog2lean`, where `setup` puts it. `VERILOG2LEAN_CACHE` names another place.

If the library and the Python code come from different versions, the commands print a warning. Lean still checks each
proof, but a generated file may ask for a theorem that is not there.

`YOSYS` and `YOSYS_SLANG` name other Yosys programs, `SV2V` an sv2v and `CADICAL` a SAT solver.

To remove everything, delete `~/verilog2lean` and `~/.cache/verilog2lean`.
