import Reader
open Verilog2Lean.Circuit Verilog2Lean.NBA Verilog2Lean.NBA.Reader
namespace PairDemo
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

def text := include_str "guarded_pair.sv"
theorem accepted : (parse text).isSome := by decide +kernel
def code := translate text accepted

theorem all_traces (initial : Env) (inputs : Nat → Env) (n : Nat) :
    code.compiledStateAt initial inputs n = (design text accepted).process.stateAt initial inputs n :=
  (compile_trace text accepted initial inputs n).1

def lowered : Netlist :=
  ⟨[], [
    ⟨8,5,.mux (.input 1) (.lit 0) (.input 6)⟩,
    ⟨8,6,.mux (.input 1) (.lit 0) (.mux (.input 2) (.input 4)
      (.mux (.input 3) (.bin .add (.input 6) (.lit 1)) (.input 6)))⟩
  ], [⟨8,11,.input 5⟩, ⟨8,12,.input 6⟩]⟩

theorem compiled : code = lowered := by rfl

theorem datapath (q u : Env) :
    code.compiledStep q u 8 5 = (if u 1 1 = 1 then 0 else q 8 6) ∧
    code.compiledStep q u 8 6 =
      (if u 1 1 = 1 then 0 else if u 1 2 = 1 then u 8 4 else
        if u 1 3 = 1 then q 8 6 + 1 else q 8 6) := by
  rw [compiled, Netlist.step_correct]
  simp [Netlist.step, lowered, Program.tick, Program.wires, Netlist.source,
    Binding.source, install, write, Expr.eval, Binary.apply]

#print axioms all_traces
#print axioms datapath
end PairDemo
