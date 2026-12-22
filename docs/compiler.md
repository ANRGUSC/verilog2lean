# Where the verified translation starts

The proof starts at a Lean term of type `Verilog2Lean.Circuit.Netlist`. The compiler
turns each expression into an optimized stack program and replaces the reference
interpreter's chain of wire updates with an indexed table. For every initial state,
every input stream and every clock index, the compiled machine returns exactly
the state and output values of the reference interpreter.

This statement concerns the generated circuit. Equating that term with the
original RTL requires separate evidence for parsing, parameter elaboration,
synthesis passes, signal naming and cell lowering. Also, preserving a faulty
circuit's behavior is possible. A functional specification needs its own proof.

## Reading a circuit

In [Compiler.lean](../Verilog2Lean/Compiler.lean), `Expr w` evaluates to `BitVec w`.
An environment takes a width and a numeric ID. Arithmetic wraps modulo
$2^w$. Operands of a binary operation have equal width, so all coercions are
explicit. The operators include bitwise AND, OR, XOR, complement, addition,
subtraction, multiplication, signed and unsigned division and remainder, three shifts, equality, signed and unsigned order,
one-bit selection, concatenation, constant part selection, zero extension and
sign extension. Concatenation places the first operand at the high end.
Resizing to a smaller width retains the low bits. A shift count is the unsigned
value of the entire second word. The IR uses two-state values.

In [Netlist.lean](../Verilog2Lean/Netlist.lean), one tick works as follows.

1. Start with the current inputs. Overwrite the register locations with the
   current state.
2. Evaluate each gate in order. Later gates see earlier results.
3. Evaluate every register and output expression against the same completed
   wire environment. A register update cannot affect a sibling update on the
   same edge. Outputs describe the combinational values **before** the edge.
4. Return separate next-state and output banks. Locations outside each
   returned bank read as zero. No default initial state is assumed.

Use `let p := design.program` outside a simulation loop and
`p.tick indexed state inputs` inside. This shares bytecode between cycles
and evaluates the combinational DAG once per tick.

## What Lean checks

| Theorem | Exact scope |
| --- | --- |
| `eval_plug`, `plug_assoc` | Connecting formal ports to expressions agrees with evaluating in the connected environment. Nested connections compose. |
| `optimize_correct` | Constant arithmetic and comparison folding, constant branch elimination, and cancellation of double complement preserve every value. |
| `emit_correct` | For any stack and any continuation, executing the emitted prefix is equivalent to pushing the expression value and running the continuation. |
| `compile_correct`, `checked` | The complete program leaves exactly one additional result and preserves every older stack entry. No underflow or default value is required. |
| `compile_length` | The emitted instruction count is at most the input expression tree's node count. This counts a reference to a shared DAG node once per occurrence and gives no bound on bit-operation cost. |
| `indexed_correct` | The hash-map implementation agrees extensionally with functional updates, even when the base environment contains arbitrary values. |
| `Netlist.step_correct`, `Netlist.observe_correct` | The compiled tick agrees on all registers and outputs, for arbitrary state and inputs. |
| `Netlist.stateAt_correct`, `Netlist.trace_correct` | Equality holds at every natural-number cycle along arbitrary input streams. |
| `Netlist.independent` | Given successful validation, two environments agreeing on declared inputs and registers produce equal next-state and output banks. |

The source and bytecode interpreter use the same Lean word operations. The
simulation proof verifies instruction selection, sequencing, argument order,
coercion at stack boundaries and result extraction. It does not independently
justify the mapping from each Verilog operator to those word operations.

## Validation and proof replay

[Validate.lean](../Verilog2Lean/Validate.lean) checks positive widths, unique IDs,
exact widths at each reference, in-range slices and declaration order. Register
IDs are in scope for all combinational expressions. Gate IDs enter scope after
the corresponding expression. Output IDs are destinations only. The external
input list contains pairs of width and ID, including any explicit choice ports.

```lean
import Verilog2Lean.Validate
open Verilog2Lean.Circuit

def delay : Netlist :=
  { gates := []
    next := [⟨8, 2, .input 1⟩]
    outputs := [⟨8, 3, .input 2⟩] }

#guard delay.valid [(8, 1)]
#guard !delay.valid [(7, 1)]
#guard !delay.valid [(8, 1), (8, 2)]

example (s : Env) (u : Nat → Env) (t : Nat) :
    delay.compiledObserve (delay.compiledStateAt s u t) (u t) =
      delay.observe (delay.stateAt s u t) (u t) :=
  delay.trace_correct s u t

#print axioms Netlist.trace_correct
#print axioms Netlist.independent
```

Run `lake build Verilog2Lean.Validate`, then `lake env lean Example.lean` on
the snippet. The `#guard` commands are executable checks. They do not supply
a proof term to `Netlist.independent`. The compiler equivalence theorem holds
even for a malformed list because the reference language gives such a list an
ordered evaluation semantics. Always run validation separately. The theorem
cannot imply that a gate list conforms to an external RTL specification.

Run `lake env lean tests/Compiler.lean` to check malformed DAG rejection,
instruction semantics and a width-parametric property. In the latter example
two registers swap on every edge. A gate reads their XOR, which must equal
the initial XOR at every cycle. A sequential, in-place update would instead
copy one register to both positions on the first edge.

The [kernel certificate](known.md) uses a proved equivalent binary trie to discharge concrete validator obligations.
