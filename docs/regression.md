# Regression suite

```sh
bash scripts/regress.sh quick     # under 3 minutes, before each commit
bash scripts/regress.sh full      # about 15 minutes, before a pull request
bash scripts/regress.sh corpus    # hours, before a release
```

| Tier | Parts | Where it runs |
| --- | --- | --- |
| `quick` | the Lean library and its audits, the front end, all past wrong readings, installation, documents | your machine, [Verify](../.github/workflows/verify.yml) |
| `full` | `quick`, `core`, `assertions`, `vhdl`, `reader`, `widths`, `adder`, `tutorials`, `picorv32` | your machine. CI runs the same parts in several workflows. |
| `corpus` | about 200 public projects, development designs only | your machine, or the [benchmark workflow](../.github/workflows/benchmark.yml). Held-out sets run only there. |

Every part also runs alone, for example `bash scripts/regress.sh vhdl`. The parts need Yosys 0.52 or later, Icarus Verilog and Lean. `vhdl` needs
GHDL. `picorv32` needs a native `yosys` and the network, and `corpus` needs Verilator and much disk space.

## What each test guards

| Part | Test | Guards against |
| --- | --- | --- |
| core | `tests/Audit.lean`, `tests/Compiler.lean` | an axiom beyond the three standard ones, wrong instructions, malformed circuits that pass validation, the order of reset and enable |
| core | `tests/test_frontend.py` | constructs that must be refused, changed files after translation, contracts with two meanings, false properties that pass |
| core | `tests/test_soundness.py` | models that say more than the source: unknown values, conflicts, races, delays, latches, case hints |
| core | `tests/test_fidelity.py` | sources that a Yosys parser reads wrongly, and memory images that the sidecar does not list |
| core | `tests/test_assumptions.py` | a refusal, an option or an ignored diagnostic that [the list of assumptions](assumptions.md) leaves out |
| core | `differential/independent.py` | a model that differs from Icarus on one of 140 designs by an author who had not seen the translator |
| core | `differential/fuzz.py` | a model that differs from Icarus or Verilator on random programs |
| core | `tests/test_history.py` | past errors that no other test covers |
| core | `tests/test_sva.py` | a wrong reading of `assert property`, by random properties against a separate implementation |
| core | `tests/test_induct.py` | an encoder that differs from Lean's or from the simulator, assumptions that are lost, proofs that survive a changed circuit |
| core | `tests/test_invariants.py` | faults that break no assertion, runs that ignore an assumption, false claims that Lean lets pass |
| core | `tests/test_fifos.py` | lost recognition of one of sixteen FIFO styles, queue claims about broken FIFOs |
| core | `tests/test_interfaces.py` | wrong rules, and failures that the simulator does not confirm |
| core | `tests/test_known.py` | certificates that survive a changed model, a timeout or a foreign axiom |
| core | `tests/test_compose.py`, `tests/Compose.lean`, `examples/compose/check.sh` | a contract for a broken block, a system whose circuit, claim or connections were changed, a misread reset |
| core | `tests/test_install.py` | commands that work only inside the repository, a Yosys that is too old, a library of another version |
| core | `tests/test_bench.py` | results of single designs of a sealed held-out set in any output, and shards that lose or repeat a design |
| core | `tests/test_docs.py` | documents whose commands or links do not work, versions that differ |
| core | `differential/run.py`, `differential/test_runner.py` | models that differ from Icarus Verilog on arithmetic, shifts, memories and hierarchy, and a runner that accepts bad data |
| core | `differential/hardware.py` | a model that fixes a bit which four-state simulation leaves unknown, on latches, gated clocks, pads, division and memories |
| core | `examples/slot`, `examples/arbiter.sv` and other examples | proofs in the documentation that no longer pass |
| assertions | `properties/test_check.py`, `properties/test_english.py`, `properties/check.sh` | wrong or empty proofs of sampled assertions, English rules with two meanings, a false rule that passes |
| assertions | `properties/test_sat.py`, `properties/compare.sh` | a verdict on which Lean and a SAT solver disagree |
| widths | `properties/test_scale.py`, `properties/scale.py` | incomplete or unbalanced measurements at six widths |
| vhdl | `vhdl/test_frontend.py`, `vhdl/check.sh` | VHDL that must be refused, proofs that survive a changed circuit, differences from GHDL |
| reader | `source/check.sh`, `source/diff.sh`, `source/import.sh` | a wrong reading in the reader that is proved in Lean, by 256 states against Icarus Verilog |
| adder | `examples/adder2/check.sh` | broken code in [the interactive guide](https://anrgusc.github.io/verilog2lean/) |
| tutorials | `scripts/docs.py` on [the tutorials](tutorials/README.md) | commands and outputs in the text that are no longer right |
| picorv32 | `examples/picorv32/run.sh` | a broken processor proof |
| corpus | `bench/run.py`, `bench/proofs.py` | lower acceptance, new disagreements with Verilator, fewer proofs or faults caught |

The workflow [Clean install](../.github/workflows/install.yml) follows [the installation guide](install.md) word by word on a new machine and then runs the tutorials.

## Past wrong readings

Each of these errors once gave a wrong model, a wrong claim or a wrong count. Each has a test.

| Error | Test |
| --- | --- |
| Conflicting drivers became a constant | `test_soundness.test_conflicting_drivers` |
| An explicit unknown value became a constant | `test_soundness.test_unknown_branch_stays_open`, `differential/hardware/unknowns.sv` |
| `unique`, `priority` and case directives dropped the order of branches | `test_soundness.test_first_match_wins_under_case_hints` |
| A structure member was read as a new net | `test_soundness.test_struct_member_is_not_an_implicit_net` |
| Races between clocked processes were not reported | `test_soundness.test_simulation_order_needs_an_explicit_reading` |
| Incomplete sensitivity lists were not reported | `test_soundness.test_incomplete_sensitivity_needs_an_explicit_reading` |
| `40'h8000000000` was negative beside a real number | `test_soundness.test_real_arithmetic_avoids_yosys` |
| `'1` in a parameter or an enumeration was 1 | `test_soundness.test_all_ones_in_a_constant` |
| A latch beside registers had no time between clock edges | `test_soundness.test_latch_beside_registers_sees_time_between_edges` |
| `initial assume` counted in every cycle | `test_soundness.test_an_initial_assumption_holds_only_at_first` |
| A clocked assumption counted between two edges | `test_soundness.test_a_clocked_assumption_holds_only_at_edges` |
| Two processes that write one word had a fixed winner | `test_soundness.test_write_collisions_between_processes_stay_open` |
| Text that is not compiled was judged | `test_soundness.test_only_compiled_text_is_judged` |
| A diagnostic behind a file name was not judged | `test_history.test_a_diagnostic_behind_a_file_name_is_seen` |
| Two equal assertions became one | `test_history.test_two_assertions_of_one_condition_keep_their_names` |
| The benchmark counted shared tri-state nets as conflicts | `test_history.test_a_shared_tristate_net_is_no_conflict` |
| A search for facts about a large memory took all memory of the machine | `test_induct.test_a_large_memory_stays_small_for_the_solver` |
| All facts of a design were lost when Lean's time ended | `test_induct.test_an_invariant_in_stages` |
| The order of facts depended on the version of Yosys | `test_induct.test_the_order_does_not_depend_on_wire_numbers` |
| Proved rules counted as open after sv2v dropped their names | `test_interfaces.test_rules_keep_their_place_after_sv2v` |
| YoWASP Yosys did not see files below `/tmp` | `test_install.test_yowasp_below_tmp` |
| A write to a part of a memory word `[0:15]` went to the wrong end | `test_fidelity.test_part_of_an_upward_memory_word` |
| The same, for a name inside a list of declarations or behind a macro or a type | `test_fidelity.test_part_of_an_upward_memory_word_in_a_list` |
| A write `mem[a][i -: 4]` that begins below the word was lost | `test_fidelity.test_part_select_that_begins_below_a_memory_word` |
| A write `o[i -: 4]` that begins below the vector was lost | `test_fidelity.test_part_select_that_begins_below_the_vector` |
| The same, for a vector `[0:7]` | `test_fidelity.test_part_select_that_begins_below_an_upward_vector` |
| A write to `{c, o[i]}` lost the part for `o` | `test_fidelity.test_chosen_place_inside_a_concatenated_target` |
| An index that left its dimension took the next element | `test_fidelity.test_index_past_an_inner_dimension` |
| A cast such as `byte'(x)` lost its sign | `test_fidelity.test_cast_to_a_signed_type` |
| An inout argument of a task was not copied in | `test_fidelity.test_inout_argument_of_a_task` |
| Memory bits were fixed to 0 before the first write | `test_fidelity.test_memory_bits_are_open_before_the_first_write` |
| A signal that a function hides from `always @*` was not reported | `test_fidelity.test_star_misses_what_a_function_reads` |
| With `--sv2v`, a shift count beyond 32 bits was cut | `test_fidelity.test_long_shift_counts_through_sv2v` |
| A memory image with an unusual ending was not listed | `test_fidelity.test_memory_images_of_any_name_are_recorded` |
| A memory image named by a parameter was not listed | `test_fidelity.test_memory_images_named_by_a_parameter_are_recorded` |

## Gaps

* The benchmark harness has few unit tests. Errors in its counting would show only in review.
* No test runs `verilog2lean crosscheck` on a design on which the two front ends differ.
* CI runs the suite with Yosys 0.52. With YoWASP Yosys 0.72 as the only Yosys, it runs the tutorials and the Python tests. The parts `quick`, `core`,
  `assertions`, `reader`, `widths`, `adder` and `tutorials` passed with it by hand on December 25, 2026.
* CI starts the corpus tier by hand. So a loss on public designs shows only when someone starts it.
* No test measures time or memory against a limit.
