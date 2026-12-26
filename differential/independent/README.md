# Blind fixtures for an RTL-to-Lean translator

140 designs, each `THEME/NAME.sv` with a hand-written reference `THEME/NAME.py`, in the format of `fixture-format.md`.

## Who wrote this and how

An AI agent (Claude Opus 5.6) wrote the set on 2026-12-25. It had not seen the translator, its documentation, tests or issues, and did not run it. It read only `fixture-format.md` and, for the size-cast question, two public Accellera sv-bc committee pages (message 11518 and the text of Mantis 2269).

1. Each design aims at a rule of IEEE 1800-2017 that tools often get wrong, or at a common piece of RTL.
2. Each `Reference` was written from the intended behaviour (integer arithmetic, queues, lists of bits), not from the RTL text. The same agent wrote both, so a shared misreading of the standard is possible.
3. `check.py` drives `STIMULUS` through Icarus 12 (four-state) and Verilator 5.020 (two-state) and compares every bit just before the active edge.
4. Each difference was settled by the rules of the standard. The remaining ones are in the `NOTE` of the file and below.

`src/*.txt` holds the bundles as written; `tools/build.py` splits them into the fixture files and adds the shared helpers (`mask`, `sx`, `mix`, `Base`) to each `.py`, so that each file stands alone. The clause numbers and titles were cited from memory, without a copy of the standard at hand.

## Protocol

- A sample applies all inputs while the clocks are idle (low for a posedge clock, high for a negedge one), compares the outputs, pulses the ticking clocks at one instant and returns them to idle. The inputs hold during the whole pulse, so one tick also contains the opposite edge (`clocking/both_edges`).
- Single-clock designs tick at every sample. With two clocks each sample draws a random subset, possibly empty.
- Call `outputs(inputs)` and then `clock(inputs, edges)` at every sample, also when `edges` is empty: asynchronous resets and latches act without a clock edge.
- `ASYNC` lists resets that are top-level inputs. `clocking/async_load` derives its set and clear inside.
- `EXPECT` is "open" when some output bits are x or z in normal use, or simulation and hardware differ for a reachable input. Registers that are unknown only before their reset or first load count as "accept". "refuse" means that no single two-valued circuit is faithful.

Run `python3 check.py [--verilator] [--seed N] [THEME/NAME ...]`. `tools/toggle.py` lists output bits that never take both values; those left are constant by design (zero extension, constants).

## Counts

| Theme | Fixtures |
|---|---|
| clocking | 10 |
| control | 11 |
| expr | 23 |
| hierarchy | 9 |
| memory | 8 |
| open | 17 |
| param | 9 |
| process | 10 |
| select | 10 |
| subprogram | 7 |
| system | 20 |
| types | 6 |

By `EXPECT`: 123 accept, 9 open, 8 refuse.

## Check results

- Icarus (seeds 1, 2 and 3 alike): 127 agree, 12 unsupported, 1 DIFF; 333168 known bits compared at seed 1, 4202 bits marked unknown, of which Icarus shows x or z in 3795.
- Verilator (seed 1, known bits only, asynchronous resets first seen inactive): 132 agree, 4 unsupported, 3 DIFF, 1 no output.
- Every fixture agrees with at least one of the two simulators.
- Confirmed by Verilator only, as Icarus 12 does not support the syntax: control/case_inside, control/for_break, control/nested_loops, control/unique_priority, hierarchy/interface_function, hierarchy/interface_modports, memory/rom_case_vs_array, select/array_patterns, select/packed_multi, types/packed_union, types/struct_array_mem, types/struct_layout.
- `verilator --lint-only -Wno-fatal` parses all files but: expr/literal_truncation, subprogram/const_recursion, types/enum_values.
- Bits marked unknown where Icarus shows 0 or 1: open/if_on_x (107), open/race_blocking (209), open/two_processes_one_var (91). These depend on a race or on a free start value.

## Notes and disagreements

- `control/case_sizing`: Verilator 5.020 differs on y_mix for s = 4'hF: it takes the item -1. By 12.5 all items and the selector are sized and typed together, so the unsigned 5'd15 makes s zero extended and -1 is 32'hFFFFFFFF. Icarus agrees with the reference.
- `expr/case_equality`: Verilator 5.020 cannot simulate this file behind a test bench (the z digit makes it treat a as a tristate port); it parses it.
- `expr/literal_truncation`: Verilator 5.020 rejects the oversized literal as an error; the standard says that it is truncated and Icarus agrees.
- `expr/size_cast_context`: The operand is sized as in an assignment to an n-bit vector ("the value that a packed array type with a single [n-1:0] dimension would hold after being assigned the expression"). A first draft of the reference took the operand as self determined; the text and both simulators contradict that.
- `hierarchy/port_resize`: Icarus 12 differs on part_into_s and sum_in. It sign extends the part select s[3:0], which 11.8.1 makes unsigned, and it computes u + s in 4 bits, although 10.8 makes an input port connection an assignment-like context of the port's 8 bits. Verilator agrees with the reference.
- `open/if_on_x`: Before mode is loaded the simulator shows known values (else branch, default item, known = 0). The reference marks those bits unknown on purpose, as they depend on the free start value.
- `open/inverter_loop`: Verilator 5.020 stops with 'did not converge', as it has no x to settle on.
- `open/star_function_hidden`: Verilator 5.020 inlines the function and so also reacts to m; Icarus follows the implicit list as the reference does.
- `select/write_out_of_range`: Verilator 5.020 drops the whole write part_dn[i -: 4] when i < 3; by 11.5.1 the bits inside the range are written. Icarus agrees with the reference.
- `subprogram/const_recursion`: Verilator 5.020 cannot evaluate recursive constant functions and rejects the file; 13.4.3 allows them and Icarus agrees with the reference.
- `types/enum_values`: Verilator 5.020 rejects the signed int enumeration at the step from -1 to 0 as a wrap-around; that step is legal under 6.19 and Icarus agrees with the reference.

## Fixtures

| Fixture | What it does | Expect |
|---|---|---|
| clocking/async_load | An asynchronous set and an asynchronous clear that are never active together, on two flags. | accept |
| clocking/both_edges | One register on the rising and one on the falling edge of the same clock, passing data in half cycles. | accept |
| clocking/derived_clock | A counter on a clock divided by two flip-flops, with data that comes straight from an input. | accept |
| clocking/enable_priority | Reset, clear, load and enable with an explicit order, plus a register without reset next to one with it. | accept |
| clocking/gated_clock | A latch-based clock gate: the enable is taken while the clock is low. | accept |
| clocking/initial_values | Registers that start from declaration initialisers and an initial block and have no reset at all. | accept |
| clocking/negedge_clock | A design whose only clock is active on the falling edge, with an asynchronous reset. | accept |
| clocking/reset_variants | Four registers with synchronous and asynchronous resets of both polarities. | accept |
| clocking/two_clocks | Two unrelated clocks: a toggle request crosses through a two-stage synchroniser into a pulse counter. | accept |
| clocking/two_edges_two_clocks | Two clocks of opposite active edge, each with its own synchronous reset and an exchange of data. | accept |
| control/case_inside | case inside with ranges, wildcards and single values, first match first. | accept |
| control/case_sizing | All case items and the selector are widened to the widest and are signed only if all are signed. | accept |
| control/case_true | The reversed form case (1'b1) with computed items, plus a default in the middle and one that falls to a prior value. | accept |
| control/casex_items | casex with x and z digits as do-not-cares and a comma list of items. | accept |
| control/casez_overlap | Overlapping casez items: the first match wins, with ? and z as wildcards. | accept |
| control/dangling_else | An else belongs to the nearest if, whatever the indentation says. | accept |
| control/for_break | Search loops that leave early with break and skip with continue. | accept |
| control/named_disable | The Verilog-2005 way to leave a loop: disable of a named block. | accept |
| control/nested_loops | Nested loops build a transposed bit matrix and a triangular parity. | accept |
| control/unique_priority | unique, unique0 and priority qualifiers on full and non-overlapping decisions do not change the result. | accept |
| control/while_repeat | while and repeat loops with bounds that a tool can find from the operand width. | accept |
| expr/carry_context | Sums whose carry survives or is lost depending on the width of the surrounding context. | accept |
| expr/case_equality | Case equality and wildcard equality against literals that contain x and z digits. | accept |
| expr/compare_width | Comparison operands are sized to the wider side, so an overflow is seen or not. | accept |
| expr/compound_assign | Compound assignment evaluates its right side at the width of the target and wraps. | accept |
| expr/concat_repl | Concatenation, replication, nested replication and a concatenation as assignment target. | accept |
| expr/divmod_signed | Signed division truncates toward zero and the remainder takes the sign of the dividend. | accept |
| expr/fill_literals | Unbased unsized literals take the width of their context. | accept |
| expr/literal_truncation | Literals with more digits than their size allows are cut on the left, and shorter ones are padded with zeros. | accept |
| expr/literals | Based, signed, truncated, underscored and negated literals. | accept |
| expr/logic_ops_value | Logical operators give one unsigned bit and test the whole operand, not bit 0. | accept |
| expr/mixed_sign | One unsigned operand turns the whole expression unsigned, so signed operands are zero extended. | accept |
| expr/mul_width | Products in narrow and wide contexts with mixed signedness. | accept |
| expr/power_op | Power operator with unsigned and signed bases, with wrap at the context width. | accept |
| expr/precedence | Operator precedence and associativity without parentheses. | accept |
| expr/real_constants | Real parameters converted to integers by rounding, with ties away from zero. | accept |
| expr/reductions | Reduction operators on whole expressions whose operand is self determined. | accept |
| expr/select_is_unsigned | A part select of a signed vector is unsigned even if it covers the whole vector. | accept |
| expr/shift_amount | Shift amounts are self determined and unsigned, and amounts at or past the width empty the value. | accept |
| expr/shift_arith | The operator >>> replicates the sign only if the whole expression is signed. | accept |
| expr/size_cast_context | A widening size cast acts like an assignment to that width, so the carry inside the cast is kept. | accept |
| expr/size_casts | Size, sign and type casts on signed and unsigned values. | accept |
| expr/ternary_sign | The unselected branch of a conditional still decides the sign and width of the result. | accept |
| expr/unary_widen | Unary minus and inversion act after the operand is widened to the context. | accept |
| hierarchy/gate_primitives | Gate primitives with several inputs, buffers with several outputs and a structural full adder. | accept |
| hierarchy/implicit_nets | An undeclared name in a port connection or on the left of an assign is a one-bit net. | accept |
| hierarchy/inout_pad | A bidirectional pad between two modules: a register file side and a host side that take turns. | accept |
| hierarchy/instance_array | An array of instances takes one bit slice each from a wide connection and shares a scalar one. | accept |
| hierarchy/interface_function | Two interface instances passed whole to a crossing module, with a function inside the interface. | accept |
| hierarchy/interface_modports | A valid/ready producer and consumer joined by an interface with modports and a parameter. | accept |
| hierarchy/name_connections | Implicit .name and .* connections next to explicit overrides and an open output. | accept |
| hierarchy/port_resize | Port connections of the wrong width are cut or extended, and the sign of the source decides how. | accept |
| hierarchy/tristate_bus | An internal bus driven by one of three tristate buffers, exactly one of them enabled. | accept |
| memory/dual_port | Two write ports and two read ports; port B has priority when both write the same word. | accept |
| memory/odd_depth | A six-word memory with a three-bit address: writes past the end vanish and reads there are masked. | accept |
| memory/ram_byte_enable | RAM with four byte enables, written through a loop, and asynchronous read. | accept |
| memory/ram_read_first | Synchronous RAM that returns the old word when it reads the address being written. | accept |
| memory/ram_write_first | Synchronous RAM with new-data read behaviour, once by a blocking write and once by a registered address. | accept |
| memory/register_file | Register file with a hard-wired zero register, two read ports and forwarding of the word being written. | accept |
| memory/rom_case_vs_array | The same table as a constant unpacked array, as a packed parameter and as a case statement. | accept |
| memory/two_clock_ram | A memory written on one clock and read on another, with simultaneous ticks. | accept |
| open/async_set_reset | The classic flip-flop with asynchronous reset and set, where the reset is released under an active set. | open |
| open/comb_loop | Two gates in a ring form a set/reset latch without any latch statement. | refuse |
| open/conditional_x_merge | A conditional with an unknown condition merges its branches bit by bit, and logic with x keeps controlled bits. | open |
| open/divide_by_zero | Division and remainder by an input that can be zero. | open |
| open/if_on_x | An if on an unknown register takes its else branch, although hardware may take either. | open |
| open/incomplete_sensitivity | A combinational-looking block whose sensitivity list lacks one of its inputs. | refuse |
| open/intra_delay | Delays in an assign and inside a clocked block, which synthesis has to ignore or refuse. | refuse |
| open/inverter_loop | A net that depends on its own inversion while an input is high. | refuse |
| open/no_reset_counter | A counter with neither reset nor initial value, beside a register that becomes known by loading. | open |
| open/out_of_range_read | Bit, part and word selects whose index can leave the declared range. | open |
| open/race_blocking | Two clocked processes, one writing a variable with a blocking assignment that the other reads. | refuse |
| open/star_function_hidden | always @* does not see the module signals that only the called function reads. | refuse |
| open/tristate_output | A top-level output that floats when it is not enabled, and an internal bus with an idle state. | open |
| open/two_drivers | Two continuous assignments drive one net and can disagree. | refuse |
| open/two_processes_one_var | One register written by two clocked processes with nonblocking assignments. | refuse |
| open/uninit_memory | A memory without initial contents, read before all its words have been written. | open |
| open/x_assigned | A decoder that gives x on purpose for the codes that should not occur. | open |
| param/generate_chain | A ripple adder and a parity chain built by generate for with references into neighbouring blocks. | accept |
| param/generate_if_case | Generate if and case choose hardware, and the branch not taken may hold code that would not fit. | accept |
| param/genvar_arith | Genvar arithmetic: a doubling step, nested loops and a reduction tree in one flat vector. | accept |
| param/macros | Text macros with arguments, unprotected by parentheses, plus conditional compilation. | accept |
| param/overrides | Parameters set by name, by position and by defparam, with a derived localparam and a derived parameter. | accept |
| param/package_use | Constants, types and functions from packages, by wildcard import, explicit import and scope operator. | accept |
| param/param_types | An untyped parameter takes the size and sign of its value, a typed one converts the value. | accept |
| param/recursive_module | A module that instantiates itself with a smaller width to count ones. | accept |
| param/type_parameter | A module with a type parameter, used with an unsigned, a signed and a struct type. | accept |
| process/blocking_order | Blocking temporaries in a clocked block, read after the write in one place and before it in another. | accept |
| process/comb_chain | Combinational blocks and assigns written in reverse order of their data flow. | accept |
| process/comb_function_read | always_comb is sensitive to the module signals that a called function reads. | accept |
| process/comb_reassign | One combinational block that reads and rewrites its own variables several times. | accept |
| process/last_nba_wins | Several nonblocking assignments to one register in one block: the last one executed wins for each bit. | accept |
| process/latch_enable | Transparent latches, one with an enable and one with a clear, feeding a flip-flop. | accept |
| process/latch_missing_case | A combinational block that leaves an output unassigned in some cases, so that output is a latch. | accept |
| process/loop_index_shared | A loop writes registers through blocking and nonblocking assignments, so one is a wire chain and one a shift. | accept |
| process/nba_index_time | The index and right side of a nonblocking write are evaluated when the statement runs, not when the update lands. | accept |
| process/nba_swap | Nonblocking assignments swap two registers and rotate a third without a temporary. | accept |
| select/array_patterns | Assignment patterns fill unpacked arrays from left to right in their declared order. | accept |
| select/array_queries | Array query functions drive loop bounds over vectors with unusual ranges. | accept |
| select/ascending_vec | A vector declared [0:7] keeps its leftmost bit most significant in arithmetic and slices. | accept |
| select/index_width | Index arithmetic is self determined: a sized sum wraps, an unsized one does not. | accept |
| select/indexed_parts | Indexed part selects up and down on descending and ascending vectors. | accept |
| select/offset_ranges | Vectors with ranges that do not start at zero, one with negative bounds. | accept |
| select/packed_multi | Two- and three-dimensional packed arrays: element, slice, bit and whole-vector access. | accept |
| select/swap_lhs | Selects on both sides of clocked assignments: rotate, swap and a dynamic nibble write. | accept |
| select/unpacked_multi | Two-dimensional unpacked register array with full reset, written at one element and read at another. | accept |
| select/write_out_of_range | Writes to bits that do not exist are dropped, and a part select writes only its bits in range. | accept |
| subprogram/clocked_task | A task called from a clocked block makes nonblocking updates to module registers. | accept |
| subprogram/const_recursion | Recursive automatic functions evaluated on constants to size and fill the design. | accept |
| subprogram/function_basics | Functions truncate and extend arguments, return through their name or return, and keep the declared sign. | accept |
| subprogram/function_loop_accum | A function that uses its own name as accumulator inside a loop, with local variables. | accept |
| subprogram/runtime_recursion | A recursive function called on a signal with a constant depth argument. | accept |
| subprogram/side_variables | Void functions and tasks that read and write module variables directly. | accept |
| subprogram/task_arguments | Task output and inout arguments are copied out at the end of the call, in order. | accept |
| system/alu_flags | ALU with carry, overflow, zero and sign flags, and a signed and an unsigned less-than. | accept |
| system/arbiters | A fixed-priority arbiter by two's complement and a round-robin arbiter with a rotating mask. | accept |
| system/async_fifo | Dual-clock FIFO with Gray pointers and two-stage synchronisers. | accept |
| system/barrel_lzc | Rotator built in logarithmic stages, a rotate by a doubled vector and a leading-zero counter. | accept |
| system/booth_mul | Combinational radix-4 Booth multiplier for signed operands. | accept |
| system/deserialiser | Serial to parallel converter, MSB first, with a frame marker, a bit counter and a held output word. | accept |
| system/fixed_point | Q4.4 signed multiply with rounding half up, truncation and a leaky integrator. | accept |
| system/fsm_onehot | One-hot sequence detector for 1011 with overlap, written with reversed case and parameters as indices. | accept |
| system/fsm_two_process | Mealy and Moore outputs of a state machine with an enum state, a next-state block and defaults. | accept |
| system/gray_counter | A Gray counter with its binary shadow and a converter back. | accept |
| system/lfsr_crc | A maximal-length Galois LFSR and a CRC-8 that takes one byte per clock through a loop. | accept |
| system/pipeline_stall | Three-stage pipeline with stall and flush, valid bits and data that travels with them. | accept |
| system/pwm_debounce | PWM whose compare value loads only at the wrap, and a debouncer that needs three equal samples. | accept |
| system/restoring_divider | Combinational restoring divider unrolled in a loop, with a defined answer for a zero divisor. | accept |
| system/saturating_math | Signed saturating add and subtract, unsigned saturating add and absolute value. | accept |
| system/shift_add_mul | Sequential shift-and-add multiplier with start, busy and done. | accept |
| system/skid_buffer | Two-entry skid buffer with registered ready on a valid/ready stream. | accept |
| system/sync_fifo | Five-word FIFO with wrapping pointers, a count and simultaneous push and pop. | accept |
| system/uart_tx | Serial transmitter with a divided bit rate, start, eight data bits LSB first, odd parity and stop. | accept |
| system/updown_counter | Up/down counter that saturates at both ends next to a modulo-10 counter with carry out. | accept |
| types/enum_values | Enumerations whose members continue from the last explicit value, with a signed and a sized base. | accept |
| types/packed_union | A packed union gives several views of the same bits. | accept |
| types/signed_struct | Signed members keep their sign in expressions while the packed struct as a whole follows its own declaration. | accept |
| types/struct_array_mem | A small table of packed structs with writes to a single member. | accept |
| types/struct_layout | The first member of a packed struct is the most significant, also when structs nest. | accept |
| types/struct_ports | Packed structs as top-level ports, held in a register and compared as a whole. | accept |

## Clauses

| Clause | Count | Fixtures |
|---|---|---|
| 4.4.2 active and NBA event regions | 2 | derived_clock, two_clocks |
| 4.5 SystemVerilog simulation reference algorithm | 3 | gated_clock, comb_loop, comb_chain |
| 4.6 determinism | 2 | blocking_order, last_nba_wins |
| 4.7 nondeterminism | 2 | race_blocking, two_processes_one_var |
| 4.8 race conditions | 2 | race_blocking, two_processes_one_var |
| 4.9.4 nonblocking assignment | 2 | nba_index_time, nba_swap |
| 5.7.1 integer literal constants | 4 | fill_literals, literal_truncation, literals, x_assigned |
| 6.3.1 logic values | 1 | tristate_output |
| 6.5 nets and variables | 1 | two_drivers |
| 6.6.1 wire and tri nets | 4 | inout_pad, tristate_bus, tristate_output, two_drivers |
| 6.8 variable declarations | 3 | initial_values, no_reset_counter, uninit_memory |
| 6.9.1 specifying vectors | 2 | ascending_vec, offset_ranges |
| 6.10 implicit declarations | 1 | implicit_nets |
| 6.11 integer data types | 1 | size_casts |
| 6.12.1 conversion | 1 | real_constants |
| 6.18 user-defined types | 2 | package_use, struct_ports |
| 6.19 enumerations | 2 | fsm_two_process, enum_values |
| 6.19.3 enumerated types in type-checking and expressions | 1 | enum_values |
| 6.20.2 value parameters | 3 | real_constants, rom_case_vs_array, param_types |
| 6.20.3 type parameters | 1 | type_parameter |
| 6.20.4 local parameters | 3 | overrides, const_recursion, fsm_onehot |
| 6.24.1 cast operator | 2 | size_cast_context, size_casts |
| 7.2.1 packed structures | 5 | packed_union, signed_struct, struct_array_mem, struct_layout, struct_ports |
| 7.3.1 packed unions | 1 | packed_union |
| 7.4.1 packed arrays | 4 | ascending_vec, indexed_parts, offset_ranges, packed_multi |
| 7.4.2 unpacked arrays | 3 | array_patterns, unpacked_multi, struct_array_mem |
| 7.4.3 operations on arrays | 8 | dual_port, ram_read_first, ram_write_first, register_file, two_clock_ram, uninit_memory, async_fifo, sync_fifo |
| 7.4.5 multidimensional arrays | 2 | packed_multi, unpacked_multi |
| 7.4.6 indexing and slicing of arrays | 6 | odd_depth, ram_byte_enable, out_of_range_read, packed_multi, unpacked_multi, struct_array_mem |
| 7.6 array assignments | 1 | array_patterns |
| 9.2.1 initial procedures | 1 | initial_values |
| 9.2.2.1 general purpose always procedure | 2 | incomplete_sensitivity, latch_missing_case |
| 9.2.2.2 combinational logic always_comb procedure | 5 | register_file, inverter_loop, comb_chain, comb_reassign, fsm_two_process |
| 9.2.2.2.1 implicit always_comb sensitivities | 1 | comb_function_read |
| 9.2.2.2.2 always_comb compared to always @* | 2 | star_function_hidden, comb_function_read |
| 9.2.2.3 latched logic always_latch procedure | 2 | gated_clock, latch_enable |
| 9.2.2.4 sequential logic always_ff procedure | 12 | async_load, enable_priority, reset_variants, async_set_reset, no_reset_counter, two_processes_one_var, latch_enable, pipeline_stall, pwm_debounce, skid_buffer, uart_tx, updown_counter |
| 9.3.4 block names | 1 | named_disable |
| 9.4.1 delay control | 1 | intra_delay |
| 9.4.2 event control | 12 | async_load, both_edges, derived_clock, gated_clock, negedge_clock, reset_variants, two_clocks, two_edges_two_clocks, two_clock_ram, async_set_reset, incomplete_sensitivity, async_fifo |
| 9.4.2.2 implicit event_expression list | 2 | incomplete_sensitivity, star_function_hidden |
| 9.4.5 intra-assignment timing controls | 1 | intra_delay |
| 9.6.2 disable statement | 1 | named_disable |
| 10.3 continuous assignments | 3 | comb_loop, inverter_loop, comb_chain |
| 10.3.3 continuous assignment delays | 1 | intra_delay |
| 10.4.1 blocking procedural assignments | 6 | ram_write_first, race_blocking, blocking_order, comb_reassign, loop_index_shared, side_variables |
| 10.4.2 nonblocking procedural assignments | 14 | both_edges, dual_port, ram_read_first, blocking_order, last_nba_wins, loop_index_shared, nba_index_time, nba_swap, swap_lhs, clocked_task, deserialiser, pipeline_stall, skid_buffer, sync_fifo |
| 10.7 assignment extension and truncation | 3 | concat_repl, fill_literals, port_resize |
| 10.8 assignment-like contexts | 1 | port_resize |
| 10.9.1 array assignment patterns | 2 | rom_case_vs_array, array_patterns |
| 10.9.2 structure assignment patterns | 1 | struct_layout |
| 11.3.2 operator precedence | 1 | precedence |
| 11.3.3 using integer literals in expressions | 1 | literals |
| 11.4.1 assignment operators | 1 | compound_assign |
| 11.4.2 increment and decrement operators | 1 | compound_assign |
| 11.4.3 arithmetic operators | 7 | divmod_signed, mul_width, unary_widen, divide_by_zero, no_reset_counter, arbiters, updown_counter |
| 11.4.3 arithmetic operators, table 11-4 | 1 | power_op |
| 11.4.3.1 arithmetic expressions with unsigned and signed types | 1 | divmod_signed |
| 11.4.4 relational operators | 5 | compare_width, mixed_sign, alu_flags, pwm_debounce, restoring_divider |
| 11.4.5 equality operators | 3 | case_equality, compare_width, if_on_x |
| 11.4.6 wildcard equality operators | 1 | case_equality |
| 11.4.7 logical operators | 3 | logic_ops_value, unary_widen, conditional_x_merge |
| 11.4.8 bitwise operators | 4 | unary_widen, conditional_x_merge, arbiters, gray_counter |
| 11.4.9 reduction operators | 2 | reductions, gray_counter |
| 11.4.10 shift operators | 6 | shift_amount, shift_arith, alu_flags, barrel_lzc, fixed_point, gray_counter |
| 11.4.11 conditional operator | 6 | precedence, ternary_sign, tristate_bus, conditional_x_merge, tristate_output, x_assigned |
| 11.4.12 concatenation operators | 11 | carry_context, concat_repl, swap_lhs, alu_flags, barrel_lzc, booth_mul, deserialiser, lfsr_crc, saturating_math, shift_add_mul, uart_tx |
| 11.4.12.1 replication operator | 1 | concat_repl |
| 11.4.13 set membership operator | 1 | case_inside |
| 11.5.1 vector bit-select and part-select addressing | 12 | nested_loops, select_is_unsigned, out_of_range_read, genvar_arith, ascending_vec, index_width, indexed_parts, offset_ranges, swap_lhs, write_out_of_range, barrel_lzc, struct_layout |
| 11.5.2 array and memory addressing | 4 | odd_depth, ram_byte_enable, rom_case_vs_array, out_of_range_read |
| 11.6.1 rules for expression bit lengths | 18 | case_sizing, carry_context, compare_width, compound_assign, fill_literals, logic_ops_value, mul_width, power_op, reductions, shift_amount, size_cast_context, ternary_sign, unary_widen, index_width, fixed_point, restoring_divider, saturating_math, shift_add_mul |
| 11.6.2 example of expression bit-length problem | 1 | carry_context |
| 11.8.1 rules for expression types | 14 | case_sizing, literals, mixed_sign, mul_width, select_is_unsigned, shift_arith, size_casts, ternary_sign, port_resize, param_types, booth_mul, fixed_point, saturating_math, signed_struct |
| 11.8.2 steps for evaluating an expression | 2 | mixed_sign, shift_arith |
| 12.4 conditional if-else statement | 2 | dangling_else, if_on_x |
| 12.4.1 if-else-if construct | 2 | enable_priority, dangling_else |
| 12.4.2 unique-if, unique0-if, and priority-if | 1 | unique_priority |
| 12.5 case statement | 7 | case_sizing, case_true, casez_overlap, if_on_x, x_assigned, latch_missing_case, fsm_two_process |
| 12.5.1 case statement with do-not-cares | 2 | casex_items, casez_overlap |
| 12.5.2 constant expression in case statement | 2 | case_true, fsm_onehot |
| 12.5.3 unique-case, unique0-case, and priority-case | 1 | unique_priority |
| 12.5.4 set membership case statement | 1 | case_inside |
| 12.7.1 the for-loop | 7 | for_break, nested_loops, loop_index_shared, arbiters, booth_mul, lfsr_crc, restoring_divider |
| 12.7.2 the repeat loop | 1 | while_repeat |
| 12.7.3 the foreach-loop | 1 | nested_loops |
| 12.7.4 the while-loop | 1 | while_repeat |
| 12.7.5 the do...while-loop | 1 | while_repeat |
| 12.8 jump statements | 1 | for_break |
| 13.3 tasks | 3 | clocked_task, side_variables, task_arguments |
| 13.4 functions | 2 | function_basics, lfsr_crc |
| 13.4.1 return values and void functions | 3 | function_basics, function_loop_accum, side_variables |
| 13.4.2 static and automatic functions | 3 | const_recursion, function_loop_accum, runtime_recursion |
| 13.4.3 constant functions | 1 | const_recursion |
| 13.5 subroutine calls and argument passing | 2 | function_basics, task_arguments |
| 13.5.1 pass by value | 1 | task_arguments |
| 20.5 conversion functions | 1 | real_constants |
| 20.6.2 expression size system function | 2 | type_parameter, array_queries |
| 20.7 array querying functions | 1 | array_queries |
| 22.5.1 `define | 1 | macros |
| 22.5.2 `undef | 1 | macros |
| 22.6 `ifdef, `else, `elsif, `endif, `ifndef | 1 | macros |
| 22.8 `default_nettype | 1 | implicit_nets |
| 23.2.2 port declarations | 2 | inout_pad, struct_ports |
| 23.3.2 module instantiation syntax | 1 | recursive_module |
| 23.3.2.3 connecting module instance using implicit named port connections (.name) | 1 | name_connections |
| 23.3.2.4 connecting module instance using wildcard named port connections (.*) | 1 | name_connections |
| 23.3.3 port connection rules | 2 | implicit_nets, port_resize |
| 23.3.3.1 port connection rules for nets with same-direction ports | 1 | inout_pad |
| 23.3.3.5 connecting module instances to instance arrays | 1 | instance_array |
| 23.6 hierarchical names | 1 | generate_chain |
| 23.10 overriding module parameters | 3 | overrides, param_types, type_parameter |
| 23.10.1 defparam statement | 1 | overrides |
| 25.3 interface syntax | 1 | interface_modports |
| 25.3.2 interface example using a named bundle | 1 | interface_function |
| 25.5 modports | 1 | interface_modports |
| 25.7 tasks and functions in interfaces | 1 | interface_function |
| 25.8 parameterized interfaces | 1 | interface_modports |
| 26.2 package declarations | 1 | package_use |
| 26.3 referencing data in packages | 1 | package_use |
| 27.4 loop generate constructs | 2 | generate_chain, genvar_arith |
| 27.5 conditional generate constructs | 2 | generate_if_case, recursive_module |
| 27.6 external names for unnamed generate blocks | 1 | generate_if_case |
| 28.3.6 primitive instance connection list | 1 | instance_array |
| 28.4 and, nand, nor, or, xor, and xnor gates | 1 | gate_primitives |
| 28.5 buf and not gates | 1 | gate_primitives |
| 28.6 bufif1, bufif0, notif1, and notif0 gates | 1 | tristate_bus |
| table 6-7 default initial values | 1 | uninit_memory |

## Constructs

async reset (5); signed (4); $signed (3); always @* (3); concatenation (3); ! (2); % (2); / (2); === (2); addition (2); always_comb (2); ascending range (2); case (1'b1) (2); combinational loop (2); concatenated target (2); default then override (2); extension (2); function (2); generate if (2); localparam (2); memory (2); nonblocking (2); out-of-range write (2); oversized literal (2); recursive function (2); shift (2); size cast (2); !==; !=?; #delay; $bits; $bits of a type; $clog2; $high; $increment; $left; $low; $right; $rtoi; $signed comparison; $signed of a concatenation; $size; $unsigned; &&; '0; '1; 'bz; 'x; 'z at an output; '{...}; '{name: value}; *; **; ++; +:; +: write; +=; -:; -=; .*; .name; ::; <<<; <<=; ==; ==?; >; >>>; >>>=; ?; ^; ^=; `define with arguments; `elsif; `ifdef; `undef; active high; active low; aliasing by copy; ALU; always @(a or s); always @(posedge); always_ff; always_latch; and; arbiter; argument truncation; arithmetic shift of a product; array assignment; array of structs; array view; ascending instance range; assign; assign delay; async clear; async FIFO; async set; asynchronous read; automatic function; barrel shifter; base type; begin-end; bit merge; bit select of a struct; bit write; blocking assignment across processes; blocking chain; blocking in clocked block; blocking index; blocking memory write; blocking sequence; Booth recoding; borrow; break; broadcast connection; bubble; bufif1; bypass; byte enable; byte'; call order; carry in selector; carry kept by concatenated target; case; case inside; case on concatenation; casex; casez; casez/case on a slice; clock gate; collision; combinational interface; comparison; comparison with '1; concatenated left-hand side; conditional operator; constant base; constant depth; constant function; contention; context width; continue; counter; counter wrap; CRC; cross-coupled NOR; dangling else; data argument; data exchange; debounce counter; default; default assignments; default int base; default not last; default pattern; defparam; dependent bound; dependent parameter; depth not a power of two; derived clock; deserialiser; disable; do-while; dual clock memory; dynamic part write; edge condition; edge detector; element slice; empty item statement; enable; enum; enum state; feedback in a loop; FIFO; fixed point; flat tree; flip-flop after latch; floating bus; flush; for; for loop; foreach; free-running counter; FSM; full and empty; function reading a module signal; function reading module signals; gated always_ff; generate case; generate for; generate stages; genvar; genvar doubling; Gray code; Gray pointer; guard bit; guarded read; half-cycle path; handshake; hierarchical reference to block; if; implicit conversion; implicit increment; implicit net; implicit truth of a vector; implied register; import; incomplete case; index expression; inferred latch; initial block; initial contents by loop; inout argument; inout port; inside expression; instance array; int'; integer loop variable; interface; interface function; interface parameter; interface without modport; intra-assignment delay; inversion in a comparison; item list; iterative datapath; Kernighan bit count; latch inference; latch on clock low; LFSR; load; local loop variable; localparam array; localparam index; loop in function; loop with last match winning; mask; Mealy output; member select; member write; memory without reset; missing event; missing signal; mixed ranges; mixed width; modport; multidimensional packed array; multiple drivers; multiple nonblocking; multiple procedural drivers; named block; named override; nand; narrower port; negative index; negative literal; negedge clock; nested call; nested for; nested for loop; nested generate for; nested struct; next state; no reset; no stable value; nonblocking array write; nonblocking shift; not with two outputs; offset range; one complete output; one-bit truncation; one-hot FSM; order independence; out-of-range array read; out-of-range bit select; output argument; output enable; output truncation; overflow detection; package; package function; package type; package using a package; packed struct; packed table; packed union; padded literal; parameter; parameter type; part select; part select of a memory word; partial overlap; partial remainder with an extra bit; partial write; partial x literal; partly out-of-range part select; per-instance slices; pipeline; pointer wrap at a depth that is not a power of two; posedge and negedge of one clock; posedge clock and negedge clock; positional override; power; precedence; priority casez; priority order; priority search; product; r & -r; race; race of nonblocking assignments; read during write; read during write from another clock; read first; real parameter; recursive instantiation; redefinition; reduction &; reduction after binary operator; reduction of a shift; register file; register without reset in a reset block; registered address; registered ready; repeat; replication; reset value; reset value one; resolved net; return; reversed declarations; right-associative ?:; ripple divider; ROM by case; rounding constant; saturation; self update; self-determined operand; separate processes; serialiser; several always_ff blocks; shadow register; shift register with fill; side effect on module variable; signal in interface body; signed accumulation; signed actual; signed amount; signed base; signed based literal; signed index; signed item; signed literal bounds; signed member; signed parameter; signed return type; signed type argument; signed'; simulation and synthesis mismatch; skid register; slice; stall; struct packed signed; struct port; struct register; struct view; sync clear; sync reset; synchroniser; synchronous read; task; task with nonblocking assignments; temporary; terminal count; thermometer code; toggle handshake; tri; truncating cast; truncating override; two asynchronous controls; two clock domains; two clocks; two counters; two indices; two modules on one net; two write ports in one block; typed parameter; typedef cast; unary -; unary minus; unconnected output; underscore; unequal halves; uninitialised read; uninitialised state; unique case; unique0 if; unpacked array; unpacked array written in one place; unrolled loop; unselected branch; unsigned; unsigned actual; unsigned member; unsigned mix; unsigned'; untyped parameter; valid/ready; value range; variable bit select; variable bit write; variable initialiser; void function; while; whole-struct comparison; wide amount; wider port; write first; x & 0; x ^ x; x condition; x condition in if; x in default; x in item; x propagation through +; x selector in case; x \| 1; xnor; xor of a shift; xor with three inputs; z read as x; zero divisor; zero extension; zero register; zero-guarded operand; \|; \|\|; ~; ~&; ~^; ~\|
