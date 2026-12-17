import Std

/-!
  Labelled refinement over actual clock cycles. A silent cycle can advance
  internal state. The abstract machine may also ignore such a cycle entirely.
  Only the liveness theorems require fairness.
-/
namespace Verilog2Lean.Temporal

variable {S T U V E : Type}

/-- A transition relation may quantify over arbitrary inputs and next states. -/
structure System (S E : Type) where
  init : S → Prop
  edge : S → Option E → S → Prop

/-- A pause can only be silent, with the entire state unchanged. -/
def System.move (m : System S E) (s : S) (e : Option E) (t : S) : Prop :=
  m.edge s e t ∨ (e = none ∧ s = t)

structure Invariant (m : System S E) (P : S → Prop) : Prop where
  first : ∀ s, m.init s → P s
  next : ∀ s e t, P s → m.edge s e t → P t

theorem Invariant.stable {m : System S E} {P : S → Prop}
    (h : Invariant m P) {s t : S} {e : Option E} (hs : P s)
    (step : m.move s e t) : P t := by
  rcases step with hstep | ⟨_, rfl⟩
  · exact h.next s e t hs hstep
  · exact hs

/-- Infinite trace, including the original cycle index of every visible event. -/
structure Run (m : System S E) (s : Nat → S) (e : Nat → Option E) : Prop where
  first : m.init (s 0)
  next : ∀ k, m.move (s k) (e k) (s (k+1))

theorem Run.always {m : System S E} {s : Nat → S} {e : Nat → Option E}
    (run : Run m s e) {P : S → Prop} (h : Invariant m P) (k : Nat) : P (s k) := by
  induction k with
  | zero => exact h.first _ run.first
  | succ k ih => exact h.stable ih (run.next k)

/-- A finite execution records only visible labels, even across internal steps. -/
inductive Path (m : System S E) : S → List E → S → Prop
  | nil (s : S) : Path m s [] s
  | silent {s t u es} : m.move s none t → Path m t es u → Path m s es u
  | visible {s t u e es} : m.move s (some e) t → Path m t es u → Path m s (e :: es) u

/-- The abstraction function need only simulate steps on inductive states. -/
structure Refinement (c : System S E) (a : System T E)
    (view : S → T) (good : S → Prop) : Prop where
  inv : Invariant c good
  first : ∀ s, c.init s → a.init (view s)
  next : ∀ s e t, good s → c.edge s e t → a.move (view s) e (view t)

namespace Refinement

variable {c : System S E} {a : System T E} {b : System U E}
    {f : S → T} {g : T → U} {P : S → Prop} {Q : T → Prop}

theorem step (h : Refinement c a f P) {s t : S} {e : Option E}
    (hs : P s) (edge : c.move s e t) : a.move (f s) e (f t) := by
  rcases edge with hedge | ⟨rfl, rfl⟩
  · exact h.next _ _ _ hs hedge
  · exact Or.inr ⟨rfl, rfl⟩

theorem path (h : Refinement c a f P) {s t : S} {es : List E}
    (hs : P s) (trace : Path c s es t) : Path a (f s) es (f t) := by
  induction trace with
  | nil => exact .nil _
  | silent edge _ ih => exact .silent (h.step hs edge) (ih (h.inv.stable hs edge))
  | visible edge _ ih => exact .visible (h.step hs edge) (ih (h.inv.stable hs edge))

theorem run (h : Refinement c a f P) {s : Nat → S} {e : Nat → Option E}
    (r : Run c s e) : Run a (f ∘ s) e where
  first := h.first _ r.first
  next k := h.step (r.always h.inv k) (r.next k)

/-- Lift an abstract safety property to the concrete implementation. -/
theorem lift (h : Refinement c a f P) (inv : Invariant a Q) :
    Invariant c (fun s => P s ∧ Q (f s)) where
  first s init := ⟨h.inv.first s init, inv.first _ (h.first _ init)⟩
  next s e t hs edge :=
    ⟨h.inv.next s e t hs.1 edge, inv.stable hs.2 (h.next s e t hs.1 edge)⟩

theorem trans (h : Refinement c a f P) (k : Refinement a b g Q) :
    Refinement c b (g ∘ f) (fun s => P s ∧ Q (f s)) where
  inv := h.lift k.inv
  first _ init := k.first _ (h.first _ init)
  next s e t hs edge := k.step hs.2 (h.next s e t hs.1 edge)

end Refinement

/-- The components synchronize on every visible label. During a silent
    cycle either component may pause or take a private internal step. -/
def sync (a : System S E) (b : System T E) : System (S × T) E where
  init x := a.init x.1 ∧ b.init x.2
  edge x e y := a.move x.1 e y.1 ∧ b.move x.2 e y.2

theorem Refinement.parallel
    {c : System S E} {a : System T E} {d : System U E} {b : System V E}
    {f : S → T} {g : U → V} {P : S → Prop} {Q : U → Prop}
    (h : Refinement c a f P) (k : Refinement d b g Q) :
    Refinement (sync c d) (sync a b) (fun s => (f s.1, g s.2))
      (fun s => P s.1 ∧ Q s.2) where
  inv := {
    first := fun _ i => ⟨h.inv.first _ i.1, k.inv.first _ i.2⟩
    next := fun _ _ _ hs edge => ⟨h.inv.stable hs.1 edge.1, k.inv.stable hs.2 edge.2⟩ }
  first _ i := ⟨h.first _ i.1, k.first _ i.2⟩
  next _ _ _ hs edge := Or.inl ⟨h.step hs.1 edge.1, k.step hs.2 edge.2⟩

/-- A pulse may be delayed arbitrarily, but never forever. -/
def Recurs (pulse : Nat → Prop) : Prop := ∀ i, ∃ j, i ≤ j ∧ pulse j

/-- There is no uniform latency bound. While the request remains pending,
    a non-response preserves it, cannot increase rank, and must consume
    one unit of rank on each fair pulse. -/
theorem eventuallyOfRank (pending goal pulse : Nat → Prop) (rank : Nat → Nat)
    (start : Nat) (initial : pending start) (fair : Recurs pulse)
    (advance : ∀ k, start ≤ k → pending k → goal k ∨
      (pending (k+1) ∧ rank (k+1) ≤ rank k ∧ (pulse k → rank (k+1) < rank k))) :
    ∃ k, start ≤ k ∧ goal k := by
  let reached := ∃ k, start ≤ k ∧ goal k
  have keep (i j : Nat) (hi : start ≤ i) (hp : pending i) (hij : i ≤ j) :
      reached ∨ (pending j ∧ rank j ≤ rank i) := by
    induction hij with
    | refl => exact Or.inr ⟨hp, Nat.le_refl _⟩
    | step hij ih =>
      rcases ih with done | ⟨hp', hr⟩
      · exact Or.inl done
      have hj := Nat.le_trans hi hij
      rcases advance _ hj hp' with yes | ⟨hp'', hle, _⟩
      · exact Or.inl ⟨_, hj, yes⟩
      · exact Or.inr ⟨hp'', Nat.le_trans hle hr⟩
  have descend (n : Nat) :
      reached ∨ ∃ i, start ≤ i ∧ pending i ∧ rank i + n ≤ rank start := by
    induction n with
    | zero => exact Or.inr ⟨start, Nat.le_refl _, initial, Nat.le_refl _⟩
    | succ n ih =>
      rcases ih with done | ⟨i, hi, hp, hn⟩
      · exact Or.inl done
      obtain ⟨j, hij, pulsej⟩ := fair i
      rcases keep i j hi hp hij with done | ⟨hpj, hr⟩
      · exact Or.inl done
      have hj := Nat.le_trans hi hij
      rcases advance j hj hpj with yes | ⟨hp', _, hlt⟩
      · exact Or.inl ⟨j, hj, yes⟩
      · have lt := hlt pulsej
        exact Or.inr ⟨j+1, by omega, hp', by omega⟩
  rcases descend (rank start + 1) with done | ⟨_, _, _, h⟩
  · exact done
  · omega

namespace Handshake

variable {α : Type}

inductive Event (α : Type) where
  | accept (payload : α)
  | deliver (payload : α)

structure Input (α : Type) where
  request : Option α
  grant : Bool

structure Slot (α : Type) where
  value : Option α
  remaining : Nat

/-- Abstract one-place queue. No silent transitions are required by the spec. -/
inductive Action : Option α → Option (Event α) → Option α → Prop
  | push (x : α) : Action none (some (.accept x)) (some x)
  | pop (x : α) : Action (some x) (some (.deliver x)) none

theorem acceptedValue {s t : Option α} {x : α} (act : Action s (some (.accept x)) t) :
    t = some x := by
  cases act
  rfl

def spec (α : Type) : System (Option α) (Event α) where
  init x := x = none
  edge := Action

/-- Issue only into an empty slot. Service consumes a configurable number of
    grants. A stalled or busy slot ignores additional requests. -/
def tick (delay : Nat) (s : Slot α) (i : Input α) : Option (Event α) × Slot α :=
  match s.value with
  | none =>
    match i.request with
    | none => (none, s)
    | some x => (some (.accept x), ⟨some x, delay⟩)
  | some x =>
    if i.grant then
      match s.remaining with
      | 0 => (some (.deliver x), ⟨none, 0⟩)
      | n+1 => (none, ⟨some x, n⟩)
    else (none, s)

def impl (α : Type) (delay : Nat) : System (Slot α) (Event α) where
  init s := s = ⟨none, 0⟩
  edge s e t := ∃ i, tick delay s i = (e, t)

/-- Local proof covering all inputs, all payload types and all delays. -/
theorem simulates (α : Type) (delay : Nat) :
    Refinement (impl α delay) (spec α) Slot.value (fun s => s.remaining ≤ delay) where
  inv := {
    first := by rintro _ rfl; exact Nat.zero_le _
    next := by
      rintro ⟨_ | x, n⟩ e t hn ⟨⟨_ | y, _ | _⟩, edge⟩ <;>
        cases n <;> simp [tick] at hn edge <;> obtain ⟨rfl, rfl⟩ := edge <;>
        simp <;> omega }
  first := by rintro _ rfl; rfl
  next := by
    rintro ⟨_ | x, n⟩ e t _ ⟨⟨_ | y, _ | _⟩, edge⟩ <;>
      cases n <;> simp [tick] at edge <;> obtain ⟨rfl, rfl⟩ := edge
    all_goals first | exact Or.inr ⟨rfl, rfl⟩ | exact Or.inl (.push _) | exact Or.inl (.pop _)

/-- Concrete clocked execution from reset for an arbitrary input stream. -/
def states (delay : Nat) (u : Nat → Input α) : Nat → Slot α
  | 0 => ⟨none, 0⟩
  | n+1 => (tick delay (states delay u n) (u n)).2

def events (delay : Nat) (u : Nat → Input α) (n : Nat) : Option (Event α) :=
  (tick delay (states delay u n) (u n)).1

theorem execution (delay : Nat) (u : Nat → Input α) :
    Run (impl α delay) (states delay u) (events delay u) where
  first := rfl
  next n := Or.inl ⟨u n, rfl⟩

/-- Unbounded safety. The abstract trace alternates matching accept/deliver
    events, with silent clocks at arbitrary positions. -/
theorem queueSafety (delay : Nat) (u : Nat → Input α) :
    Run (spec α) (Slot.value ∘ states delay u) (events delay u) :=
  (simulates α delay).run (execution delay u)

theorem delivery (delay : Nat) (u : Nat → Input α) (x : α) (start : Nat)
    (pending : (states delay u start).value = some x)
    (fair : Recurs (fun k => (u k).grant = true)) :
    ∃ k, start ≤ k ∧ events delay u k = some (.deliver x) := by
  refine eventuallyOfRank (fun k => (states delay u k).value = some x) _
    _ (fun k => (states delay u k).remaining) start pending fair ?_
  intro k _ hp
  simp only [states, events, tick, hp]
  cases hg : (u k).grant with
  | false => simp [hp]
  | true =>
    cases hn : (states delay u k).remaining with
    | zero => simp
    | succ n => simp

/-- End-to-end response for every accepted request. The grant premise does
    not mention the output or latency. No premise constrains request data. -/
theorem response (delay : Nat) (u : Nat → Input α) (x : α) (n : Nat)
    (accepted : events delay u n = some (.accept x))
    (fair : Recurs (fun k => (u k).grant = true)) :
    ∃ k, n < k ∧ events delay u k = some (.deliver x) := by
  apply delivery delay u x (n+1) _ fair
  have step := (queueSafety delay u).next n
  rw [accepted] at step
  rcases step with act | ⟨impossible, _⟩
  · exact acceptedValue act
  · cases impossible

end Handshake

end Verilog2Lean.Temporal
