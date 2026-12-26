# Third-party software

Verilog2Lean is distributed under the [BSD 3-Clause License](LICENSE). The package contains only code of this
project. It installs or runs the programs below, which keep their own licenses. This list is a help and no legal advice.
The text that comes with each program decides.

| Program | How it is used | License |
| --- | --- | --- |
| Lean 4 and Lake | run as a program, installed by you | Apache-2.0 |
| CaDiCaL | run as a program, comes with Lean | MIT |
| Yosys | run as a program, installed by you | ISC, with parts under other licenses |
| YoWASP Yosys, with the slang front end | run as a program, optional extra `slang` | ISC for the package |
| yowasp-runtime, wasmtime, platformdirs, click | installed with YoWASP Yosys | ISC, Apache-2.0 with LLVM exception, MIT, BSD-3-Clause |
| Icarus Verilog | run as a program, optional | GPL-2.0-or-later, with parts under other licenses |
| sv2v | run as a program, optional | see its own project |
| Verilator | benchmark only | LGPL-3.0 or Artistic-2.0 |
| GHDL | VHDL checks only | GPL-2.0-or-later, with parts under other licenses |

The licenses come from the metadata of the Python packages, the copyright files of the Debian and Ubuntu packages, and
the license files of the Lean release.

* The [PicoRV32 demo](examples/picorv32/) downloads PicoRV32 and RV2Lean at fixed commits. Neither is part of this
  repository. The demo itself carries an [MIT notice](examples/picorv32/LICENSE).
* The [benchmark](bench/) names public projects by commit and downloads them on request. It contains none of their code.
