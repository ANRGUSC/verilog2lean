# Assumptions, trusted parts and unsupported constructs

A theorem from this project is about a generated Lean circuit. This page lists what stands between that circuit
and your source: what is trusted, how the source is read where the standard leaves room or a simulator behaves
otherwise, and what is refused. [A test](../tests/test_assumptions.py) compares the lists with the code, so that a new
refusal, option or ignored diagnostic cannot be added without a line here.

## What is proved, tested and trusted

| Part | Status |
|---|---|
| Lean circuit to compiled Lean program | Proved for every state, input and cycle. [Compiler reference](compiler.md) |
| Theorems about a generated circuit | Checked by Lean's kernel with `propext`, `Classical.choice` and `Quot.sound` only. `tests/Audit.lean` and the audit of each generated file show the axioms. |
| Register cells to next-state functions | Proved for each design by a [separate certificate](translation.md#certifying-register-lowering), if you run it |
| Source to netlist: Yosys, slang, sv2v | **Trusted.** Tested below, and compared by [crosscheck](../verilog2lean/crosscheck.py), if you run it |
| Netlist to Lean circuit: [lower.py](../verilog2lean/lower.py), [expr.py](../verilog2lean/expr.py) | **Trusted.** Tested below |
| Checks on the text: [sources.py](../verilog2lean/sources.py), [processes.py](../verilog2lean/processes.py), parts of [frontend.py](../verilog2lean/frontend.py) | **Trusted** to find what they look for. They read text with regular expressions, not a full parser. They miss code that macros build. |
| Checks on the syntax tree and the netlist of Yosys: [syntax.py](../verilog2lean/syntax.py), other parts of [frontend.py](../verilog2lean/frontend.py) | **Trusted** to find what they look for. They run after macros and includes are settled. |
| Assertions to registers: [sva.py](../verilog2lean/sva.py) | **Trusted.** Tested against a second implementation in `tests/test_sva.py` |
| Lean's kernel, Python, the operating system | **Trusted** |
| Icarus Verilog, Verilator, the Z3 solver | Used in tests only. No theorem depends on them. |

The tests of the trusted path are finite:

* [140 independent fixtures](../differential/README.md#independent-fixtures), written by an agent that had not seen the translator
* [random programs](../differential/README.md#random-programs)
* [public RTL](../bench/README.md)
* [regressions](../tests/test_fidelity.py) for each wrong model that these found

## How the source is read

Each line names what shows it. The fixtures are in [differential/independent](../differential/independent), with the
differences and their causes in [causes.json](../differential/causes.json).

| Assumption | Shown by |
|---|---|
| A bit is 0 or 1, never x or z. Where the source leaves a bit open, the model has every value, as an input that you see. | fixtures `open/x_assigned`, `open/uninit_memory`, `open/divide_by_zero` |
| An open value is the same for everyone who reads it. For an unknown net u, `u ^ u` is 0 in the model and x in a simulator. | fixture `open/conditional_x_merge` |
| An unknown condition is true or false, and each of the two is modeled. A simulator takes the else branch or the default item, and drops a write to an unknown index. So before the reset a simulator can show a value that the model never has, and `v === 1'b1 \|\| v === 1'b0` is always 1. | fixture `open/if_on_x`, random programs 3065 and 3066 |
| Registers and memories start with any value. Values from `initial` are recorded in the sidecar and are not assumed. | fixture `clocking/initial_values`, `test_memory_bits_are_open_before_the_first_write` |
| Inputs are stable around each clock edge. There is no setup or hold time, no glitch and no metastability. | the format of the fixtures |
| Asynchronous resets act on levels. When one of a set and reset pair ends, the other acts at once. A simulator waits for the next event. The sidecar notes such registers as `level_controls`. | fixture `open/async_set_reset`, `test_set_beside_reset_is_noted` |
| `unique`, `priority`, `full_case` and `parallel_case` have no effect. The first match wins. | `test_first_match_wins_under_case_hints` |
| `SYNTHESIS` and `YOSYS` are defined. Branches for simulation are not part of the design. | `test_only_compiled_text_is_judged` |
| A memory image is read when the model is made. The sidecar lists and hashes each file whose whole name is a string in the source, also if a parameter carries it, and each file that Yosys reports as read. **Left out:** with `--slang`, an image whose name the source puts together, such as `{F, ".hex"}`. It is read and not listed. | `test_memory_images_of_any_name_are_recorded`, `test_memory_images_named_by_a_parameter_are_recorded` |
| Drive strengths, `cover property` and display statements have no meaning in the model. | `test_print_mode` |

### Options that choose a reading

Without the option, the translator refuses the construct. `--auto` adds the options that a design needs and lists them.
[What each reading means](translation.md#strict-and-automatic-settings)

| Option | Assumption that it adds |
|---|---|
| `--nondet`, `--undriven`, `--opaque` | None. Each open value, net without a driver and output of a cell without a body becomes a free input. This only adds behavior. |
| `--events` | You supply the clock edges as inputs. Any mixture of edges may come together. |
| `--levels` | You supply the clock levels, and enough samples for a change to settle. |
| `--latches` | The inputs of an open latch are stable within a sample. |
| `--tristate` | Never two drivers at once on a bidirectional port. |
| `--edge-order` | A process reads values from before the edge, also where `=` leaves the order open. Fixture `open/race_blocking` |
| `--full-sensitivity` | A process reacts to all that it reads, also if its list is incomplete. Fixtures `open/incomplete_sensitivity`, `open/star_function_hidden` |
| `--zero-delay` | Delays do not matter. Fixture `open/intra_delay` |
| `--pragmas` | The text between `translate_off` and `translate_on` does not matter. |
| `--implicit-nets`, `--late-declarations` | An undeclared name is a new one-bit net. A name may be used before its declaration. |
| `--ports-only`, `--assertions` | None about ports. Display statements are dropped, assertions become outputs. |
| `--slang`, `--sv2v`, `--single-unit`, `--defer`, `--incdir`, `--expand-memory`, `--yosys-memory-mib` | None. They choose the tool, the files and the form of the model. |

## What is refused

The names in italics are cases of `test_each_refusal`.

### Constructs that need an option

| Construct | Message | Option |
|---|---|---|
| *unknown values*, *division by zero*, a read outside a memory, writes of two processes to one word | `unknown value at y. Use --nondet for explicit fresh inputs` | `--nondet` |
| *no driver* | `Warning: Wire dut.\w is used but has no driver` | `--undriven` |
| *cell without a body* | `unsupported cell vendor at u` | `--opaque` |
| *asynchronous reset* | `unsupported cell $adff at q` | `--events` |
| *two clocks*, both edges of one clock | `multiple clocks or mixed edges` | `--events` |
| *derived clock*, gated clock | `derived or non-scalar clock`, `clock level used as data: clk`, `level-sensitive memory write` | `--levels` |
| *latch* | `unsupported cell $dlatch at q`, `latch and clock level interact`, `latch beside clocked registers needs samples between clock edges` | `--latches`, with `--events` or `--levels` |
| *bidirectional port* | `Yosys has only limited support for tri-state logic`, `inout port p` | `--tristate` |
| *delays*, specify blocks | `timing control or unsynthesized behavior in dut.sv`, `path delay or timing check at u` | `--zero-delay` |
| *translate_off* | `translate pragmas require independent checking in dut.sv`, ``Encountered `translate_off' comment`` | `--pragmas` |
| *implicit net* | ``Identifier `\w' is implicitly declared`` | `--implicit-nets` |
| *race* | `blocking assignment on an edge is read elsewhere, so simulators may disagree: dut.t in dut.sv` | `--edge-order` |
| *incomplete list* | `read but not in the sensitivity list: dut.b in dut.sv` | `--full-sensitivity` |
| *display* | `unsupported cell $print at p` | `--ports-only` |
| *assertion* | `unsupported cell $assert at a` | `--assertions` |

### Constructs without support

| Construct | Message |
|---|---|
| *force and release*, *fork*, transistor-level `tranif` | `unsynthesized behavior in dut.sv` |
| *z in a comparison* with `===`, or in an item of a plain `case` | `unresolved or high-impedance bit z at c` |
| *power* with operands that are not constant, and any other operator outside the list in [expr.py](../verilog2lean/expr.py) | `unsupported binary cell $pow`, `unsupported unary cell $x`, `unsupported cell $x at u` |
| *disable* of a named block, *loop without a fixed count*, and whatever else no parser reads | `Yosys failed: ERROR`, `sv2v failure or diagnostic: error` |
| *two drivers* on one net, unless each is a tri-state driver that the front end recognizes. Fixtures `open/two_drivers`, `open/two_processes_one_var`, `hierarchy/tristate_bus` | `unsafe Yosys diagnostic: Warning: multiple conflicting drivers`, `overlapping combinational drivers`, `constant destination or duplicate driver on bit 3` |
| *combinational cycle*. Fixture `open/inverter_loop` | `combinational cycle ('y', 1)` |
| inout argument of a task or function. `test_inout_argument_of_a_task` | `Yosys does not copy an inout argument in (dut.sv: task t); use the slang front end` |
| *large memory*, wide or clocked memory ports | `memory exceeds 4194304 bits`, `wide memory ports`, `clocked memory read port` |
| a bidirectional pin inside the design or on a cell without a body | `inout port p`, `opaque cell u with a bidirectional pin at u` |
| interface member that the parser would take for a new net | `the front end does not resolve bus.x and would invent a net for it` |
| a design without outputs, with an array of clocks, or with an empty vector | `no observable outputs`, `non-scalar clock`, `zero-width signal`, `opaque top, residual memories or processes` |
| assertions that can wait forever, have several clocks or come from macros | see [concurrent assertions](translation.md#concurrent-assertions) |

### Sources that one front end reads wrongly

These go to slang. `--auto` does that by itself. Each has a test in [test_fidelity.py](../tests/test_fidelity.py) or
[test_soundness.py](../tests/test_soundness.py).

| Construct | Message |
|---|---|
| real arithmetic | `Yosys may misread arithmetic with real numbers (dut.sv: 1.5); use the slang front end` |
| `'1` as the value of a constant | `this Yosys reads '1 as 1 in a constant (dut.sv: '1); use the slang front end or a newer Yosys` |
| a carry at a wider port | `Yosys drops the carry of an expression at a wider port (dut.u.a); use the slang front end` |
| a cast to a type, such as `byte'(x)` | `Yosys casts to a type without its sign (dut.sv: byte'(...); use the slang front end` |
| a write to a part of a memory word, unless the word surely has one downward range such as `[15:0]` | `Yosys writes to a part of a memory word [0:n] from the wrong end (dut.sv: mem); use the slang front end` |
| a write to a part of a memory word whose place depends on a signal, such as `mem[a][i -: 4]` | `Yosys may drop a write to a chosen part of a memory word (dut.sv: mem); use the slang front end` |
| a concatenated target with a select that depends on a signal, such as `{c, o[i]} <= v` | `Yosys drops a write to a chosen place inside a concatenation (dut.sv: o); use the slang front end` |
| a write `o[i -: 4]` or `o[i +: 4]` to a vector, unless its range is surely downward | `Yosys may misplace a write to a chosen part of a vector [0:n] (dut.sv: o); use the slang front end` |
| a write `s.f[i]` to a place in a member that depends on a signal | `Yosys may misplace a write to a chosen place in a member (dut.sv: s.f); use the slang front end` |
| a write `o[i -: 4]` that may begin below the vector | `Yosys drops a write to a part select that may begin below the vector (dut.sv); use the slang front end` |
| `p[i][j]` where j may leave its dimension | `Yosys lets an index leave its dimension and takes the next element (dut.sv); use the slang front end` |
| a source for which the last two rules or the rule on carries apply, with a Yosys whose netlist text has a new form. The checks would find nothing there | `this Yosys writes RTLIL in an unknown form (cell $sub 7); use the slang front end` |

Some of these rules are wider than the errors, so they also send sources to slang that Yosys reads correctly. A place
counts as constant if only constants and variables of `for` loops give it, since Yosys unrolls loops first.
There may be more constructs of this kind. The tests above are the only evidence that there are not.

### Wrong calls and checks inside the tool

`use simple filenames without spaces or metacharacters`, `expected a plain identifier, got 'x'`, `choose one SystemVerilog front end`,
`choose event inputs or sampled clock levels`, `--sv2v requested but sv2v was not found`, `yosys was not found`, `Yosys did not find shifts.v`,
`Yosys memory limit must be positive`, `unknown elaboration option in metadata`, `unknown lowering feature`,
`missing top after elaboration`, `automatic settings did not settle`.

These would show an error of the translator or a netlist of an unknown form:
`non-binary or missing SIZE in $mem_v2`, `inconsistent register width`, `output width mismatch at y`, `invalid parallel mux widths`,
`invalid mux width`, `binary width mismatch`, `comparison width mismatch`, `slice out of range`, `empty reduction`,
`$shiftx requires explicit padding policy`, `unsupported fair obligation`.

## Diagnostics that do not stop the translation

Any warning of a front end stops the translation, except these.

| Message | Why it is harmless |
|---|---|
| ``Encountered `full_case' comment`` | The hint is removed. |
| `Selection "t:$check" did not match any object` | There was nothing to select. |
| `Replacing memory \m with list of registers` | Another form of the same memory. |
| `Resizing cell port u.a from 4 bits to 8 bits` | The standard extends or cuts a connection. A lost carry is found separately. |
| `reg '\q' is assigned in a continuous assignment`, `wire '\w' is assigned in a block` | Only the kind of the declaration is unusual. |
| `Latch inferred for signal` | A latch is refused later or modeled with `--latches`. |
| `found logic loop in module` | Yosys looks at whole words. Lowering looks at bits and refuses each real cycle. |
| `Async reset value \d is not constant`, `Complex async reset for dff` | The model has the load data and the set and reset pair. |
| `asynchronous load value missing for variable` | The register keeps its value during the reset. |
| `converting real value` | Only in modules that are not in use. Others are refused. |
| `[-Wwidth-trunc]` and other remarks of slang | The standard fixes the meaning. |
| `non-edge sensitivity on a signal will be synthesized as @*` | The scan of the processes judges it. |
| `select out of bounds on signal` | A read is open and needs `--nondet`. A write has no effect. |
| `Ignoring assignment to constant bits` | A write out of range has no effect. |
| `does not allow "restrict" without "property"` | The statement is a restriction for formal tools. |
