import Std

/-!
Single-channel in-order RV32 retirement. A missing packet is a clock with
rvfi_valid = 0. The monitor distinguishes a missing clock from an error.
The carrier and instruction semantics are arguments, so the same proofs
apply to both fixed-width and mixed-width machine functions.
-/
namespace Verilog2Lean.Retirement

structure Packet where
  order : BitVec 64
  insn : BitVec 32
  pc : BitVec 32
  nextPC : BitVec 32
  trap : Bool := false
  halt : Bool := false
  intr : Bool := false
  mode : BitVec 2 := 3
  ixl : BitVec 2 := 1
  rs1 : Fin 32 := 0
  rs2 : Fin 32 := 0
  rd : Fin 32 := 0
  rs1Data : BitVec 32 := 0
  rs2Data : BitVec 32 := 0
  rdData : BitVec 32 := 0
  memAddr : BitVec 32 := 0
  readMask : BitVec 4 := 0
  writeMask : BitVec 4 := 0
  readData : BitVec 32 := 0
  writeData : BitVec 32 := 0
  deriving Repr, DecidableEq

structure Machine (A : Type) where
  active : A → Bool
  stop : A → Bool
  tick : A → Option A
  accepts : A → Packet → A → Bool

variable {A : Type} (m : Machine A)

/-- Finite, fault-free return to the first stop, with no instruction or clock budget. -/
inductive Returns : A → A → Prop
  | here {s} : m.active s = true → m.stop s = true → Returns s s
  | step {s t u} : m.active s = true → m.stop s = false → m.tick s = some t →
      Returns t u → Returns s u

theorem deterministic {s t u : A} (ht : Returns m s t) (hu : Returns m s u) : t = u := by
  induction ht with
  | here _ done =>
    cases hu with
    | here => rfl
    | step _ go => simp [done] at go
  | step _ go h _ ih =>
    cases hu with
    | here _ done => simp [done] at go
    | step _ _ h' tail =>
      rw [h] at h'
      cases h'
      exact ih tail

/-- The order counter does not silently wrap at 2^64. -/
def retire (n : Nat) (s : A) (p : Packet) : Option (Nat × A) :=
  if m.active s && !m.stop s && p.order.toNat == n then
    match m.tick s with
    | none => none
    | some t => if m.accepts s p t then some (n+1,t) else none
  else none

/-- Each node denotes one cycle. None stutters even if invalid data
ports contain arbitrary values. The outer Option represents failure. -/
def replay : List (Option Packet) → Nat → A → Option (Nat × A)
  | [], n, s => some (n,s)
  | none :: xs, n, s => replay xs n s
  | some p :: xs, n, s => (retire m n s p).bind (fun (k,t) => replay xs k t)

theorem replay_append (xs ys : List (Option Packet)) (n : Nat) (s : A) :
    replay m (xs ++ ys) n s =
      (replay m xs n s).bind (fun (k,t) => replay m ys k t) := by
  induction xs generalizing n s with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih _ _
    | some p =>
      simp only [List.cons_append, replay]
      cases retire m n s p with
      | none => rfl
      | some kt => exact ih _ _

theorem replay_stalls (d n : Nat) (s : A) :
    replay m (List.replicate d none) n s = some (n,s) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [List.replicate_succ, replay, ih]

theorem retire_sound {n k : Nat} {s t : A} {p : Packet}
    (h : retire m n s p = some (k,t)) :
    m.active s = true ∧ m.stop s = false ∧ p.order.toNat = n ∧
      m.tick s = some t ∧ m.accepts s p t = true ∧ k = n + 1 := by
  simp only [retire, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
  split at h
  · next h' =>
      split at h
      · contradiction
      · next t' ht =>
          split at h
          · next yes =>
              cases h
              exact ⟨h'.1.1,h'.1.2,h'.2,ht,yes,rfl⟩
          · contradiction
  · contradiction

/-- Check every valid cycle up to a successful return. -/
theorem replay_returns {xs : List (Option Packet)} {n k : Nat} {s t : A}
    (h : replay m xs n s = some (k,t))
    (ok : m.active t = true) (done : m.stop t = true) : Returns m s t := by
  induction xs generalizing n s with
  | nil => cases h; exact .here ok done
  | cons x xs ih =>
    cases x with
    | none => exact ih h
    | some p =>
      rw [replay] at h
      cases hp : retire m n s p with
      | none => simp [hp] at h
      | some kt =>
        obtain ⟨k',t'⟩ := kt
        obtain ⟨ha,hs,_,he,_,_⟩ := retire_sound m hp
        rw [hp] at h
        exact .step ha hs he (ih h)

/-- A software result transfers to the state reconstructed from *any*
accepted completed capture. This direction requires no fairness. -/
theorem transfer {xs : List (Option Packet)} {n k : Nat} {s t : A} {post : A → Prop}
    (spec : ∃ u, Returns m s u ∧ post u)
    (h : replay m xs n s = some (k,t))
    (ok : m.active t = true) (done : m.stop t = true) : post t := by
  obtain ⟨u,hu,hpost⟩ := spec
  rw [deterministic m (replay_returns m h ok done) hu]
  exact hpost

abbrev Stream := Nat → Option Packet

def capture (out : Stream) (i : Nat) : List (Option Packet) :=
  (List.range i).map out

theorem capture_succ (out : Stream) (i : Nat) :
    capture out (i+1) = capture out i ++ [out i] := by
  simp [capture, List.range_succ]

/-- Safety only at locally reached states, independently of termination.
A valid cycle must pass this machine's one-instruction check. -/
def Safe (out : Stream) (base : Nat) (initial : A) : Prop :=
  ∀ i n s p, replay m (capture out i) base initial = some (n,s) →
    m.active s = true → m.stop s = false → out i = some p →
    ∃ kt, retire m n s p = some kt

/-- A separate progress obligation. Infinite bubbles violate this condition. -/
def Fair (out : Stream) (base : Nat) (initial : A) : Prop :=
  ∀ i n s, replay m (capture out i) base initial = some (n,s) →
    m.active s = true → m.stop s = false →
    ∃ d p, out (i+d) = some p

theorem next_retirement {out : Stream} {base : Nat} {initial : A}
    (safe : Safe m out base initial) {i n : Nat} {s t : A}
    (seen : replay m (capture out i) base initial = some (n,s))
    (ha : m.active s = true) (go : m.stop s = false) (tick : m.tick s = some t)
    (event : ∃ d p, out (i+d) = some p) :
    ∃ j, i < j ∧ replay m (capture out j) base initial = some (n+1,t) := by
  have now (a : Nat) (h : replay m (capture out a) base initial = some (n,s))
      (p : Packet) (hp : out a = some p) :
      replay m (capture out (a+1)) base initial = some (n+1,t) := by
    obtain ⟨⟨k,u⟩,r⟩ := safe _ _ _ _ h ha go hp
    obtain ⟨_,_,_,ht,_,hk⟩ := retire_sound m r
    rw [tick] at ht
    cases ht
    subst k
    rw [capture_succ, replay_append, h, hp]
    simp [replay, r]
  obtain ⟨d,p,hd⟩ := event
  induction d generalizing i with
  | zero => exact ⟨i+1,Nat.lt_succ_self _,now i seen p hd⟩
  | succ d ih =>
    cases h : out i with
    | some q => exact ⟨i+1,Nat.lt_succ_self _,now i seen q h⟩
    | none =>
      have again : replay m (capture out (i+1)) base initial = some (n,s) := by
        rw [capture_succ, replay_append, seen, h]
        rfl
      have later : out (i+1+d) = some p := by rw [show i+1+d = i+d.succ by omega, hd]
      obtain ⟨j,hj,hr⟩ := ih again later
      exact ⟨j,by omega,hr⟩

/-- Induction on returning software, with arbitrary finite stalls at each
instruction. There is no assumed clock limit and no premise about the answer. -/
theorem eventual_return {out : Stream} {base : Nat} {initial : A}
    (safe : Safe m out base initial) (fair : Fair m out base initial)
    {s t : A} (ret : Returns m s t) {i n : Nat}
    (seen : replay m (capture out i) base initial = some (n,s)) :
    ∃ j k, i ≤ j ∧ replay m (capture out j) base initial = some (k,t) := by
  induction ret generalizing i n with
  | here => exact ⟨i,n,by omega,seen⟩
  | step ha go tick _ ih =>
    obtain ⟨j,hj,more⟩ := next_retirement m safe seen ha go tick (fair i n _ seen ha go)
    obtain ⟨a,k,ha,done⟩ := ih more
    exact ⟨a,k,by omega,done⟩

end Verilog2Lean.Retirement

namespace Verilog2Lean.Retirement

variable {A : Type} (m : Machine A)

theorem captured_prefix (out : Stream) {i j : Nat} (h : i ≤ j) :
    ∃ xs, capture out j = capture out i ++ xs := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact ⟨[],by simp⟩
  | succ d ih =>
    obtain ⟨xs,hxs⟩ := ih (by omega)
    exact ⟨xs ++ [out (i+d)], by rw [Nat.add_succ,capture_succ,hxs,List.append_assoc]⟩

theorem stopped {n k : Nat} {s t : A} {xs : List (Option Packet)}
    (done : m.stop s = true) (h : replay m xs n s = some (k,t)) : s = t := by
  induction xs with
  | nil => cases h; rfl
  | cons x xs ih =>
    cases x with
    | none => exact ih h
    | some p => simp [replay,retire,done] at h

/-- Every completed capture witnesses the local safety and progress
hypotheses on the function interval, for any continuation after return. -/
theorem witnessed {out : Stream} {base k j : Nat} {initial t : A}
    (done : m.stop t = true)
    (endAt : replay m (capture out j) base initial = some (k,t)) :
    Safe m out base initial ∧ Fair m out base initial := by
  have early (i n : Nat) (s : A)
      (seen : replay m (capture out i) base initial = some (n,s))
      (go : m.stop s = false) : i < j := by
    apply Classical.byContradiction
    intro nlt
    have late : j ≤ i := by omega
    obtain ⟨xs,h⟩ := captured_prefix out late
    rw [h,replay_append,endAt] at seen
    have eq : t = s := stopped m (xs := xs) (n := k) done seen
    rw [← eq,done] at go
    contradiction
  constructor
  · intro i n s p seen _ go hp
    obtain ⟨xs,h⟩ := captured_prefix out (show i+1 ≤ j from early i n s seen go)
    rw [h,capture_succ,hp,List.append_assoc,replay_append,seen] at endAt
    cases hr : retire m n s p with
    | none => simp [replay,hr] at endAt
    | some kt => exact ⟨kt,rfl⟩
  · intro i n s seen _ go
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt (early i n s seen go))
    apply Classical.byContradiction
    intro never
    have stalls (r : Nat) : replay m (capture out (i+r)) base initial = some (n,s) := by
      induction r with
      | zero => exact seen
      | succ r ih =>
        have no : out (i+r) = none := by
          cases h : out (i+r) with
          | none => rfl
          | some p => exact (never ⟨r,p,h⟩).elim
        rw [Nat.add_succ,capture_succ,no,replay_append,ih]
        rfl
    have eq := stalls d
    rw [endAt] at eq
    cases eq
    rw [done] at go
    contradiction

def pad (xs : List (Option Packet)) : Stream := fun n => xs[n]?.join

theorem capture_pad (xs : List (Option Packet)) : capture (pad xs) xs.length = xs := by
  apply List.ext_getElem
  · simp [capture]
  · intro i _ h
    simp [capture,pad,h]

theorem witness_stream {base k : Nat} {initial t : A} {xs : List (Option Packet)}
    (done : m.stop t = true) (h : replay m xs base initial = some (k,t)) :
    Safe m (pad xs) base initial ∧ Fair m (pad xs) base initial := by
  apply witnessed m (j := xs.length) (k := k) done
  rw [capture_pad,h]

end Verilog2Lean.Retirement
