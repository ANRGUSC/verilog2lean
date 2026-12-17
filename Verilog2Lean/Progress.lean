import Verilog2Lean.Temporal

/-!
Progress of a blocking ready/valid transaction. Time is an unbounded sequence
of sampled active edges. A request must survive a stall, including its payload.
A completion is indexed by the cycle at which the request was observed pending,
so an earlier, unrelated response cannot discharge its obligation.
-/
namespace Verilog2Lean.Progress

open Verilog2Lean.Temporal

variable {α : Type}

structure Bus (α : Type) where
  request : Nat → Option α
  ready : Nat → Bool

/-- The source cannot retract or change a stalled request. -/
def Stable (b : Bus α) : Prop :=
  ∀ t x, b.request t = some x → b.ready t = false → b.request (t+1) = some x

/-- First handshake of the transaction outstanding at cycle s. -/
def Ack (b : Bus α) (s t : Nat) : Prop :=
  s ≤ t ∧ b.ready t = true ∧ ∃ x,
    b.request t = some x ∧
    ∀ j, s ≤ j → j < t → b.request j = some x ∧ b.ready j = false

theorem ack_unique {b : Bus α} {s t u : Nat} (ht : Ack b s t) (hu : Ack b s u) :
    t = u := by
  obtain ⟨st, rt, _, _, waitT⟩ := ht
  obtain ⟨su, ru, _, _, waitU⟩ := hu
  rcases Nat.lt_trichotomy t u with h | h | h
  · have low := (waitU t st h).2
    simp [rt] at low
  · exact h
  · have low := (waitT u su h).2
    simp [ru] at low

/-- Weak response fairness. Idle intervals impose no requirement on memory. -/
def Fair (b : Bus α) : Prop :=
  ∀ s x, (∀ j, s ≤ j → b.request j = some x) → ∃ t, s ≤ t ∧ b.ready t = true

def Served (b : Bus α) : Prop :=
  ∀ s x, b.request s = some x → ∃ t, Ack b s t

/-- If the same request is outstanding from s forever, the first ready
cycle suffices. The proof also handles requests that vanish after service. -/
theorem served_of_fair {b : Bus α} (safe : Stable b) (fair : Fair b) : Served b := by
  intro s x issue
  apply Classical.byContradiction
  intro never
  have waiting (j : Nat) (sj : s ≤ j) : b.request j = some x ∧ b.ready j = false := by
    induction j using Nat.strongRecOn with
    | ind j ih =>
      have earlier : ∀ i, s ≤ i → i < j → b.request i = some x ∧ b.ready i = false :=
        fun i si ij => ih i ij si
      have pending : b.request j = some x := by
        by_cases atStart : j = s
        · exact atStart.symm ▸ issue
        · cases j with
          | zero => omega
          | succ k =>
            have prev := earlier k (by omega) (Nat.lt_succ_self _)
            exact safe _ _ prev.1 prev.2
      refine ⟨pending, ?_⟩
      cases r : b.ready j with
      | false => rfl
      | true => exact False.elim (never ⟨j, sj, r, x, pending, earlier⟩)
  obtain ⟨t, st, response⟩ := fair s x (fun j sj => (waiting j sj).1)
  have low := (waiting t st).2
  simp [response] at low

theorem served_iff_fair {b : Bus α} (safe : Stable b) : Served b ↔ Fair b := by
  refine ⟨?_, served_of_fair safe⟩
  intro served s x pending
  obtain ⟨t, st, ready, _⟩ := served s x (pending s (Nat.le_refl _))
  exact ⟨t, st, ready⟩

/-- done s k means the operation waiting at s completes at cycle k.
Completion on the handshake cycle is allowed. -/
abbrev Completion := Nat → Nat → Prop

def Earned (b : Bus α) (done : Completion) : Prop :=
  ∀ s k, done s k → ∃ t, Ack b s t ∧ t ≤ k

def Completes (b : Bus α) (done : Completion) : Prop :=
  ∀ s x, b.request s = some x → ∃ k, s ≤ k ∧ done s k

/-- A local proof obligation after the response. A finite rank can depend on
the operation and the current state, with no global latency limit. -/
structure Drain (b : Bus α) (done : Completion) where
  active : Nat → Nat → Prop
  rank : Nat → Nat → Nat
  accept : ∀ s t, Ack b s t → active s t
  step : ∀ s k, active s k → done s k ∨ (active s (k+1) ∧ rank s (k+1) < rank s k)

theorem completes_of_fair {b : Bus α} {done : Completion}
    (safe : Stable b) (fair : Fair b) (localProgress : Drain b done) :
    Completes b done := by
  intro s x issue
  obtain ⟨t, ack⟩ := served_of_fair safe fair s x issue
  have tick : Recurs (fun _ => True) := fun k => ⟨k, Nat.le_refl _, trivial⟩
  obtain ⟨k, tk, finished⟩ := eventuallyOfRank (localProgress.active s) (done s)
    _ (localProgress.rank s) t (localProgress.accept s t ack) tick (by
      intro k _ active
      rcases localProgress.step s k active with finished | ⟨busy, drop⟩
      · exact Or.inl finished
      · exact Or.inr ⟨busy, Nat.le_of_lt drop, fun _ => drop⟩)
  exact ⟨k, Nat.le_trans ack.1 tk, finished⟩

/-- For a client with both a causality proof and a local progress proof,
response fairness is necessary and sufficient on this trace. -/
theorem completes_iff_fair {b : Bus α} {done : Completion}
    (safe : Stable b) (causal : Earned b done) (drain : Drain b done) :
    Completes b done ↔ Fair b := by
  refine ⟨?_, fun fair => completes_of_fair safe fair drain⟩
  intro complete
  apply (served_iff_fair safe).mp
  intro s x issue
  obtain ⟨k, _, finish⟩ := complete s x issue
  obtain ⟨t, ack, _⟩ := causal _ _ finish
  exact ⟨t, ack⟩

/-- Count clocks since the first ready sample at or after s. No future
information is used. At that handshake itself the count is zero. -/
def elapsed (b : Bus α) (s : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let n := elapsed b s k
    if 0 < n ∨ (s ≤ k ∧ b.ready k = true) then n+1 else 0

theorem elapsed_at_ack {b : Bus α} {s t : Nat} (ack : Ack b s t) :
    elapsed b s t = 0 := by
  obtain ⟨_, _, _, _, pending⟩ := ack
  suffices before : ∀ k, k ≤ t → elapsed b s k = 0 from before t (Nat.le_refl _)
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro h
    have prev := ih (by omega)
    by_cases sk : s ≤ k
    · have low := (pending k sk h).2
      simp [elapsed, prev, low]
    · simp [elapsed, prev, sk]

theorem elapsed_after_ack {b : Bus α} {s t k : Nat} (ack : Ack b s t) (tk : t ≤ k) :
    elapsed b s k = k - t := by
  induction k with
  | zero => simp [elapsed]
  | succ k ih =>
    by_cases endAt : t = k + 1
    · subst t
      simp [elapsed_at_ack ack]
    have prev : t ≤ k := by omega
    have go : 0 < k - t ∨ (s ≤ k ∧ b.ready k = true) := by
      by_cases same : k = t
      · subst k
        exact Or.inr ⟨ack.1, ack.2.1⟩
      · exact Or.inl (by omega)
    simp only [elapsed, ih prev, ite_eq_left go]
    omega

/-- A client that finishes exactly d cycles after the accepted response. -/
def delayed (b : Bus α) (d : Nat) : Completion :=
  fun s k => ∃ t, Ack b s t ∧ k = t + d

theorem delayed_earned (b : Bus α) (d : Nat) : Earned b (delayed b d) := by
  rintro s k ⟨t, ack, rfl⟩
  exact ⟨t, ack, Nat.le_add_right _ _⟩

def delayedDrain (b : Bus α) (d : Nat) : Drain b (delayed b d) where
  active s k := ∃ t, Ack b s t ∧ t ≤ k ∧ k ≤ t + d
  rank s k := d - elapsed b s k
  accept s t ack := ⟨t, ack, Nat.le_refl _, Nat.le_add_right _ _⟩
  step := by
    rintro s k ⟨t, ack, tk, bound⟩
    by_cases last : k = t + d
    · exact Or.inl ⟨t, ack, last⟩
    refine Or.inr ⟨⟨t, ack, by omega, by omega⟩, ?_⟩
    rw [elapsed_after_ack ack tk, elapsed_after_ack ack (by omega : t ≤ k+1)]
    omega

theorem delayed_iff_fair {b : Bus α} (safe : Stable b) (d : Nat) :
    Completes b (delayed b d) ↔ Fair b :=
  completes_iff_fair safe (delayed_earned b d) (delayedDrain b d)

def Blocked (b : Bus α) (s : Nat) (x : α) : Prop :=
  ∀ t, s ≤ t → b.request t = some x ∧ b.ready t = false

theorem obstruction {b : Bus α} {s : Nat} {x : α} (stuck : Blocked b s x) :
    ¬ Served b ∧ ¬ Fair b ∧
    ∀ done, Earned b done → (∀ k, ¬ done s k) ∧ ¬ Completes b done := by
  have issue := (stuck s (Nat.le_refl _)).1
  have noAck (t : Nat) (h : Ack b s t) : False := by
    have low := (stuck t h.1).2
    simp [h.2.1] at low
  constructor
  · intro served
    obtain ⟨t, ack⟩ := served s x issue
    exact noAck t ack
  constructor
  · intro fair
    obtain ⟨t, st, ready⟩ := fair s x fun k sk => (stuck k sk).1
    have low := (stuck t st).2
    simp [ready] at low
  intro done causal
  have never (k : Nat) (finish : done s k) : False := by
    obtain ⟨t, ack, _⟩ := causal _ _ finish
    exact noAck t ack
  refine ⟨never, ?_⟩
  intro complete
  obtain ⟨k, _, finish⟩ := complete s x issue
  exact never k finish

def stalled (x : α) : Bus α where
  request _ := some x
  ready _ := false

theorem stalled_witness (x : α) :
    Stable (stalled x) ∧ Blocked (stalled x) 0 x :=
  ⟨fun _ _ issue _ => issue, fun _ _ => ⟨rfl, rfl⟩⟩

/-- No choice of completion policy, even one that knows the whole future,
can guarantee a causally earned completion on every stable bus. -/
theorem no_unconditional_progress (x : α) :
    ¬ ∀ b : Bus α, Stable b → ∃ done, Earned b done ∧ Completes b done := by
  intro guarantee
  obtain ⟨safe, stuck⟩ := stalled_witness x
  obtain ⟨done, causal, complete⟩ := guarantee _ safe
  exact ((obstruction stuck).2.2 done causal).2 complete

/-- Fairness still allows longer stalls than any preselected finite budget. -/
theorem unbounded_latency (x : α) (budget : Nat) :
    ∃ b : Bus α, Stable b ∧ Fair b ∧ b.request 0 = some x ∧
      ∀ done, Earned b done → ∀ t, t ≤ budget → ¬ done 0 t := by
  let b : Bus α := ⟨fun _ => some x, fun k => decide (budget < k)⟩
  refine ⟨b, fun _ _ issue _ => issue, ?_, rfl, ?_⟩
  · intro s _ _
    exact ⟨s + budget + 1, by omega, decide_eq_true (by omega : budget < s + budget + 1)⟩
  · intro done causal t bound finish
    obtain ⟨j, ack, jt⟩ := causal 0 t finish
    have late : budget < j := of_decide_eq_true ack.2.1
    omega

structure Request where
  instr : Bool
  addr : BitVec 32
  strobes : BitVec 4

def sample (valid instr : Nat → Bool) (addr : Nat → BitVec 32)
    (strobes : Nat → BitVec 4) (ready : Nat → Bool) : Bus Request where
  request t := if valid t then some ⟨instr t, addr t, strobes t⟩ else none
  ready := ready

/-- Conditional adapter for a permanently blocked instruction read at address
zero. Establishing the signal premise for any particular design is separate. -/
theorem boot_obstruction (valid instr : Nat → Bool) (addr : Nat → BitVec 32)
    (strobes : Nat → BitVec 4) (ready : Nat → Bool)
    (signals : ∀ k, 3 ≤ k → valid k = true ∧ instr k = true ∧ addr k = 0 ∧
      strobes k = 0 ∧ ready k = false) :
    let b := sample valid instr addr strobes ready
    ¬ Served b ∧ ¬ Fair b ∧
    ∀ done, Earned b done → (∀ k, ¬ done 3 k) ∧ ¬ Completes b done := by
  apply obstruction (x := ⟨true, 0, 0⟩)
  intro k hk
  obtain ⟨v, i, a, s, r⟩ := signals k hk
  simp [sample, v, i, a, s, r]

end Verilog2Lean.Progress
