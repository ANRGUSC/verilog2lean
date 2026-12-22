import Verilog2Lean.Certificate
import Verilog2Lean.Register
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

-- Gate references before declaration and output-to-output reads must fail.
#guard !Netlist.valid ⟨[⟨8, 2, .input 2⟩], [], []⟩ []
#guard !Netlist.valid ⟨[], [], [⟨8, 2, .input 1⟩, ⟨8, 3, .input 2⟩]⟩ [(8, 1)]
#guard !Netlist.valid ⟨[], [], [⟨8, 2, .slice 1 (.input 1 : Expr 8)⟩]⟩ [(8, 1)]
#guard !Netlist.valid ⟨[], [], [⟨0, 2, .lit 0⟩]⟩ []
#guard !Netlist.valid ⟨[], [], [⟨8, 2, .input 1⟩]⟩ [(8, 1), (16, 1)]
#guard !Netlist.valid ⟨[], [⟨8, 2, .input 1⟩], [⟨8, 2, .input 1⟩]⟩ [(8, 1)]

-- Underflow and leftover values are errors.
#guard (evalCode 8 zeros [.bin 8 .add]).isNone
#guard (evalCode 8 zeros [.push 4, .push 3]).isNone
#guard compile (.mux (.lit 0) (.input 7) (.lit 3#8)) == [.push 3]
#guard compile (.inv (.inv (.input 13 : Expr 4))) == [.load 4 13]
#guard execute (.bin .ashr (.lit 240#8) (.lit 2#8)) zeros == 252#8
#guard execute (.bin .udiv (.lit 200#8) (.lit 7#8)) zeros == 28#8
#guard execute (.bin .urem (.lit 200#8) (.lit 7#8)) zeros == 4#8
#guard execute (.bin .sdiv (.lit 249#8) (.lit 2#8)) zeros == 253#8
#guard execute (.bin .srem (.lit 249#8) (.lit 2#8)) zeros == 255#8
#guard execute (.bin .sdiv (.lit 128#8) (.lit 255#8)) zeros == 128#8
#guard execute (.cmp .slt (.lit 240#8) (.lit 2#8)) zeros == 1#1
#guard execute (.cmp .ult (.lit 240#8) (.lit 2#8)) zeros == 0#1
#guard execute (.cat (.lit 12#4) (.lit 15#4)) zeros == 207#8
#guard execute (.sext (.lit 15#4) : Expr 8) zeros == 255#8
#guard execute (.slice 3 (.lit 244#8) : Expr 3) zeros == 6#3

/-- Sampling both registers before the edge is essential to preserve the XOR. -/
def swapRegs (w : Nat) : Netlist :=
  { gates := [⟨w, 3, .bin .xor (.input 1) (.input 2)⟩]
    next := [⟨w, 1, .input 2⟩, ⟨w, 2, .input 1⟩]
    outputs := [⟨w, 4, .input 3⟩] }

#guard (swapRegs 8).valid []

theorem swap_xor (w : Nat) (s : Env) (u : Nat → Env) (t : Nat) :
    (swapRegs w).compiledObserve ((swapRegs w).compiledStateAt s u t) (u t) w 4 =
      s w 1 ^^^ s w 2 := by
  rw [Netlist.trace_correct]
  have out (st i : Env) : (swapRegs w).observe st i w 4 = st w 1 ^^^ st w 2 := by
    simp [Netlist.observe, Netlist.source, Program.tick, Program.wires,
      swapRegs, install, Binding.source, write, Expr.eval, Binary.apply]
  have one (st i : Env) : (swapRegs w).step st i w 1 = st w 2 := by
    simp [Netlist.step, Netlist.source, Program.tick, Program.wires,
      swapRegs, install, Binding.source, write, Expr.eval]
  have two (st i : Env) : (swapRegs w).step st i w 2 = st w 1 := by
    simp [Netlist.step, Netlist.source, Program.tick, Program.wires,
      swapRegs, install, Binding.source, write, Expr.eval]
  rw [out]
  induction t with
  | zero => rfl
  | succ t ih => rw [Netlist.stateAt, one, two, BitVec.xor_comm, ih]

#print axioms swap_xor

-- Simultaneous reset and disabled enable distinguish the two synchronous cells.
def priorityCase (k : Kind) : Register :=
  ⟨8, 0, k, .lit 5, ⟨.lit 0, true⟩, ⟨.lit 0, false⟩, .lit 23, none⟩

example : (priorityCase .sdffe).lower.eval zeros = 23 := by decide +kernel
example : (priorityCase .sdffce).lower.eval zeros = 0 := by decide +kernel
example : ((priorityCase .sdffe).sample zeros).toNat ≠ ((priorityCase .sdffce).sample zeros).toNat :=
  by decide +kernel

-- Illegal cases must also be rejected by the kernel-reducible checker.
example : (Certificate.check delay [(8,1)]).isSome = true := by decide +kernel
example : (Certificate.check delay [(7,1)]).isSome = false := by decide +kernel
example : (Certificate.check delay [(8,1),(8,2)]).isSome = false := by decide +kernel
example : (Certificate.check delay []).isSome = false := by decide +kernel
example : (Certificate.check
    ⟨[],[],[⟨8,2,.slice 1 (.input 1 : Expr 8)⟩]⟩ [(8,1)]).isSome = false := by decide +kernel
