import Verilog2Lean.Netlist

/-!
One-edge sampled implications. State is sampled before each active edge.
An input stream supplies one frame per active edge. No frame is dropped.
-/
namespace Verilog2Lean.Sampled
open Circuit

abbrev Guard := Env → Env → Prop
abbrev Effect := Env → Env → Env → Env → Prop

inductive Delay where
  | same | following

def offset : Delay → Nat
  | .same => 0
  | .following => 1

/-- A consequence can compare the original frame and the selected frame.
    A "previous" term is accepted only with the following-edge operator. -/
def Holds (n : Netlist) (d : Delay) (g : Guard) (e : Effect) : Prop :=
  ∀ (s : Env) (u : Nat → Env) (t : Nat),
    g (n.compiledStateAt s u t) (u t) →
    e (n.compiledStateAt s u t) (u t)
      (n.compiledStateAt s u (t + offset d)) (u (t + offset d))

theorem following (n : Netlist) (g : Guard) (e : Effect)
    (step : ∀ s i j, g s i → e s i (n.compiledStep s i) j) :
    Holds n .following g e := by
  intro s u t h
  exact step (n.compiledStateAt s u t) (u t) (u (t+1)) h

theorem same (n : Netlist) (g : Guard) (e : Effect)
    (step : ∀ s i, g s i → e s i s i) :
    Holds n .same g e := by
  intro s u t h
  exact step (n.compiledStateAt s u t) (u t) h

/-- The universal-frame questions are also necessary because time zero can
    start at any state. In particular, the two-step observer must leave
    the initial registers free and cannot force a reset prefix. -/
theorem following_iff (n : Netlist) (g : Guard) (e : Effect) :
    Holds n .following g e ↔ ∀ s i j, g s i → e s i (n.compiledStep s i) j := by
  refine ⟨?_, following n g e⟩
  intro h s i j enabled
  exact h s (fun k => if k = 0 then i else j) 0 enabled

theorem same_iff (n : Netlist) (g : Guard) (e : Effect) :
    Holds n .same g e ↔ ∀ s i, g s i → e s i s i := by
  refine ⟨?_, same n g e⟩
  intro h s i enabled
  exact h s (fun _ => i) 0 enabled

/-- The guard can occur on a trace with arbitrary initial-register semantics. -/
def Fires (n : Netlist) (g : Guard) : Prop :=
  ∃ (s : Env) (u : Nat → Env) (t : Nat), g (n.compiledStateAt s u t) (u t)

/-- Stronger form for an input-only guard. Any existing prefix may be
    extended to a frame that enables the check, regardless of state. -/
def CanEnable (n : Netlist) (g : Guard) : Prop :=
  ∀ (s : Env) (u : Nat → Env) (t : Nat),
    ∃ v : Nat → Env, (∀ k, k < t → v k = u k) ∧
      g (n.compiledStateAt s v t) (v t)

theorem fromInputs (n : Netlist) (g : Guard)
    (i : Env) (h : ∀ s, g s i) : CanEnable n g := by
  intro s u t
  refine ⟨fun k => if k = t then i else u k, ?_, ?_⟩
  · intro k hk
    simp [Nat.ne_of_lt hk]
  · simp only [ite_true]
    exact h _

theorem firesOfCanEnable (n : Netlist) (g : Guard) (h : CanEnable n g) :
    Fires n g := by
  obtain ⟨v, _, enabled⟩ := h zeros (fun _ => zeros) 0
  exact ⟨zeros, v, 0, enabled⟩

end Verilog2Lean.Sampled
