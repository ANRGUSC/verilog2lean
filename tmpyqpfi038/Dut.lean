import Verilog2Lean.Validate
open Verilog2Lean.Circuit
namespace Generated
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
def gates0 : List Binding := [
  ⟨32, 5, (.bin .add (.zext (.input 4 : Expr 4) : Expr 32) (.lit (1#32) : Expr 32))⟩,
  ⟨1, 6, (.cmp .eq (.input 4 : Expr 4) (.lit (5#4) : Expr 4))⟩,
  ⟨1, 7, (.inv (.input 3 : Expr 1))⟩,
  ⟨1, 8, (.inv (.cmp .eq (.input 4 : Expr 4) (.lit (9#4) : Expr 4)))⟩,
  ⟨1, 9, (.mux (.input 6 : Expr 1) (.lit (1#1) : Expr 1) (.lit (0#1) : Expr 1))⟩]
def bank_gates : List Binding := [gates0].flatten
def next0 : List Binding := [
  ⟨4, 4, (.mux (.input 2 : Expr 1) (.lit (0#4) : Expr 4) (.mux (.input 3 : Expr 1) (.slice 0 (.input 5 : Expr 32) : Expr 4) (.input 4 : Expr 4)))⟩]
def bank_next : List Binding := [next0].flatten
def outputs0 : List Binding := [
  ⟨4, 10, (.input 4 : Expr 4)⟩,
  ⟨1, 11, (.bin .or (.inv (.lit (1#1) : Expr 1)) (.input 8 : Expr 1))⟩,
  ⟨1, 12, (.bin .or (.inv (.input 9 : Expr 1)) (.input 7 : Expr 1))⟩]
def bank_outputs : List Binding := [outputs0].flatten
def design : Netlist := ⟨bank_gates, bank_next, bank_outputs⟩
#guard design.valid [(1, 1), (1, 2), (1, 3)]
theorem compiled_trace (s : Env) (u : Nat → Env) (t : Nat) :
    design.compiledObserve (design.compiledStateAt s u t) (u t) =
    design.observe (design.stateAt s u t) (u t) := design.trace_correct s u t
#print axioms compiled_trace
end Generated
