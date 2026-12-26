import Verilog2Lean.Compose

/-! Checks of the contracts themselves, on small components written in Lean. -/

open Verilog2Lean.Compose

namespace ComposeTest

/-- One register, as the RTL of examples/compose/blocks.sv has it. -/
def slot : Comp Bool (Stream Nat) (Stream Nat) where
  State := Option Nat
  fwd s _ _ := (s.isSome, s.getD 0)
  bwd s _ _ ready := s.isNone || ready
  step s rst x ready := if rst then none else if s.isNone || ready then (if x.1 then some x.2 else none) else s

/-- Accepts every word, and forgets each one that comes while it is full. -/
def leaky : Comp Bool (Stream Nat) (Stream Nat) where
  State := Option Nat
  fwd s _ _ := (s.isSome, s.getD 0)
  bwd _ _ _ _ := true
  step s rst x ready := if rst then none else if s.isNone || ready then (if x.1 then some x.2 else none) else s

/-! ## The contract is not empty: a run in which words pass -/

def rst (t : Nat) : Bool := t == 0
def sent (t : Nat) : Bool × Nat := (true, t)
def taking (t : Nat) : Bool := t % 2 == 0

def left (c : Comp Bool (Stream Nat) (Stream Nat)) (s : c.State) (n : Nat) : List Nat × List Nat :=
  let state := c.states s rst sent taking
  let x : Chan Nat := ⟨sent, fun t => c.bwd (state t) (rst t) (sent t) (taking t)⟩
  let y : Chan Nat := ⟨fun t => c.fwd (state t) (rst t) (sent t), taking⟩
  (log rst x n, log rst y n)

#guard left slot none 8 = ([1, 2, 4, 6], [1, 2, 4])
#guard left leaky none 8 = ([1, 2, 3, 4, 5, 6, 7], [1, 2, 4])
#guard left (slot ⋙ slot) (none, none) 9 = ([1, 2, 4, 6, 8], [1, 2, 4])

/-! ## A block that loses words meets no contract -/

theorem leaky_fails (cap : Nat) : ¬ leaky.Meets (stage cap id) := by
  intro h
  let state := leaky.states none rst sent taking
  let x : Chan Nat := ⟨sent, fun t => leaky.bwd (state t) (rst t) (sent t) (taking t)⟩
  let y : Chan Nat := ⟨fun t => leaky.fwd (state t) (rst t) (sent t), taking⟩
  have b : leaky.Behaves rst x y := ⟨none, state, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have o := (h rst x y b).order 8 ⟨0, by decide, rfl⟩
  rw [← List.isPrefixOf_iff_prefix] at o
  exact absurd o (by decide)

/-! ## A stage that swallows everything meets no contract either, by the promise to deliver -/

def silent : Comp Bool (Stream Nat) (Stream Nat) where
  State := Unit
  fwd _ _ _ := (false, 0)
  bwd _ _ _ _ := true
  step s _ _ _ := s

theorem silent_fails (cap : Nat) : ¬ silent.Meets (stage cap id) := by
  intro h
  let x : Chan Nat := ⟨sent, fun _ => true⟩
  let y : Chan Nat := ⟨fun _ => (false, 0), taking⟩
  have b : silent.Behaves rst x y := ⟨(), fun _ => (), rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  have settled : Settled rst 0 := ⟨rfl, fun k hk => by simp [rst]; omega⟩
  obtain ⟨k, _, e⟩ := (h rst x y b).delivers 0 settled (fun _ _ _ _ _ no => by cases no) (fun t => ⟨t, Nat.le_refl _, fun v => by cases v⟩) 2 (by decide)
  have never : ∀ k, log rst y k = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [log, ih]; split <;> rfl
  rw [never k] at e
  exact absurd e (by decide)

/-! ## A receiver that refuses forever: the premise of the promise matters -/

example : ¬ Willing (⟨fun _ => (true, 0), fun _ => false⟩ : Chan Nat) := by
  intro h
  obtain ⟨k, _, e⟩ := h 0
  exact Bool.false_ne_true (e rfl)

/-! ## A loop, with assumptions that go round

`next` adds one to the number that comes back, below 4 if that is below 4. `keep` sends the number
back one cycle later, below 4 if all numbers before were. Neither can be proved alone. -/

abbrev Number : Iface := ⟨Nat, Unit⟩
abbrev Nothing : Iface := ⟨Unit, Unit⟩

def next : Comp Bool (Nothing ⊗ Number) (Number ⊗ Number) where
  State := Unit
  fwd _ _ a := let n := if a.2 = 3 then 0 else a.2 + 1; (n, n)
  bwd _ _ _ _ := ((), ())
  step s _ _ _ := s

def keep : Comp.Latched Bool Number where
  State := Nat
  fwd s _ := s
  bwd _ _ _ := ()
  step _ rst x _ := if rst then 0 else x

/-- A bound that holds only for the loop as a whole. -/
def below4 (n : Nat) : Prop := n < 4
theorem up (n : Nat) (h : below4 n) : below4 (if n = 3 then 0 else n + 1) := by
  unfold below4 at *; split <;> omega

theorem counts : (next.loop keep).Meets fun rst _ y => ∀ t, Since rst t → below4 (y.fwd t) := by
  refine Comp.loop_circular (P := fun rst out t => Since rst t → below4 (out.fwd t)) (Q := fun rst back t => Since rst t → below4 (back.fwd t)) ?_ ?_
  · rintro g x y out back ⟨_, s, _, r⟩
    have e : ∀ t, y.fwd t = (if back.fwd t = 3 then 0 else back.fwd t + 1) ∧ out.fwd t = if back.fwd t = 3 then 0 else back.fwd t + 1 :=
      fun t => ⟨congrArg Prod.fst (r.fwd t), congrArg Prod.snd (r.fwd t)⟩
    constructor
    · intro t q l
      have := q t (Nat.le_refl _) l
      rw [(e t).2]; exact up _ this
    · intro q t l
      have := q t l
      rw [(e t).1]; exact up _ this
  · rintro g out back ⟨_, s, _, r⟩ t p l
    have sent : back.fwd t = s t := r.fwd t
    cases t with
    | zero => obtain ⟨_, h, _⟩ := l; omega
    | succ t =>
      rw [sent, r.next t]
      change (if g t then 0 else out.fwd t) < 4
      split
      · decide
      · rename_i no
        exact p t (by omega) ((since_succ.mp l).resolve_right no)

end ComposeTest
