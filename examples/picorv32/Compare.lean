import Base
import Max

open Machine.RiscV RV2Lean
namespace KernelAIG

/-- The comparison circuit pairs the operand bits in descending order
in the Boolean environment. Gate indices inside each word are little-endian. -/
def X (j : Nat) := m (2 * (31 - j)) z o
def Y (j : Nat) := m (2 * (31 - j) + 1) z o

def env (x y : BitVec 32) (k : Nat) : Bool :=
  if k % 2 = 0 then x.getLsbD (31 - k/2) else y.getLsbD (31 - k/2)

def disj (u v : S) := n (a (n u) (n v))

def lt : Nat → S
  | 0 => z
  | j+1 => disj (a (n (X j)) (Y j)) (a (disj (n (X j)) (Y j)) (lt j))

def R (j : Nat) := disj (a (lt 32) (Y j)) (a (n (lt 32)) (X j))

theorem X_eq (x y : BitVec 32) (j : Nat) (h : j < 32) :
    X j (env x y) = x.getLsbD j := by
  simp [X, m, z, o, env,
    show 2 * (31 - j) / 2 = 31 - j by omega, show 31 - (31-j) = j by omega]

theorem Y_eq (x y : BitVec 32) (j : Nat) (h : j < 32) :
    Y j (env x y) = y.getLsbD j := by
  simp [Y, m, z, o, env,
    show 31 - (2 * (31 - j) + 1) / 2 = j by omega]

private theorem disj_eval (u v : S) (i : Nat → Bool) :
    disj u v i = (u i || v i) := by
  simp only [disj, n, a]
  cases u i <;> cases v i <;> rfl

private theorem low_compare (x y : BitVec 32) (j : Nat) (h : j ≤ 32) :
    lt j (env x y) = decide (x.toNat % 2^j < y.toNat % 2^j) := by
  induction j with
  | zero => simp [lt, z, Nat.mod_one]
  | succ j ih =>
    rw [lt, disj_eval]
    change ((!X j (env x y) && Y j (env x y)) ||
      (disj (n (X j)) (Y j) (env x y) && lt j (env x y))) = _
    rw [disj_eval, ih (by omega)]
    simp only [n, X_eq x y j h, Y_eq x y j h, BitVec.getLsbD,
      Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, Nat.mod_mul]
    have hx := Nat.mod_lt x.toNat (Nat.two_pow_pos j)
    have hy := Nat.mod_lt y.toNat (Nat.two_pow_pos j)
    rcases (show x.toNat / 2^j % 2 = 0 ∨ x.toNat / 2^j % 2 = 1 by omega) with e | e <;>
      rcases (show y.toNat / 2^j % 2 = 0 ∨ y.toNat / 2^j % 2 = 1 by omega) with f | f <;>
      simp [e, f] <;> omega

theorem lt_eq (x y : BitVec 32) : lt 32 (env x y) = decide (x < y) := by
  rw [low_compare x y 32 (by decide), Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt]
  rfl

theorem R_eq (x y : BitVec 32) (j : Nat) (h : j < 32) :
    R j (env x y) = (PicoMax.expected x y).getLsbD j := by
  rw [R, disj_eval]
  simp only [a, n, X_eq x y j h, Y_eq x y j h, lt_eq, PicoMax.expected]
  split <;> rename_i hxy <;> simp [hxy]

def wordAt (out : Nat → S) (i : Nat → Bool) : BitVec 32 :=
  BitVec.ofBoolListLE ((List.range 32).map (fun j => out j i))

theorem decoded (out : Nat → S) (h : ∀ j, j < 32 → out j = R j) (x y : BitVec 32) :
    wordAt out (env x y) = PicoMax.expected x y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  unfold wordAt
  refine Eq.trans (BitVec.getLsbD_ofBoolListLE (bs := (List.range 32).map (fun k => out k (env x y))) (i := j)) ?_
  simp [List.getD, hj, h j hj, R_eq x y j hj]

theorem observed (out : Nat → S) (h : ∀ j, j < 32 → out j = R j)
    (x y : BitVec 32) (seed : Nat) (s : State) :
    Correct CBigger.image (enter 0x80010000 (PicoMax.loaded x).toNat
      (PicoMax.loaded y).toNat seed s) (wordAt out (env x y)).toNat := by
  rw [decoded out h]
  exact PicoMax.store_spec x y seed s


/-- Only the first 64 input signals encode the two operands. The remaining
inputs can vary independently, including unspecified initial state and
subsequent input samples. -/
def extend (x y : BitVec 32) (other : Nat → Bool) (k : Nat) : Bool :=
  if k < 64 then env x y k else other k

private theorem xy_extend (x y : BitVec 32) (other : Nat → Bool) (j : Nat) :
    X j (extend x y other) = X j (env x y) ∧
    Y j (extend x y other) = Y j (env x y) := by
  have e : ∀ k, k < 64 → extend x y other k = env x y k :=
    fun k h => by simp only [extend, h, ↓reduceIte]
  simp only [X, Y, m, z, o, e (2 * (31-j)) (by omega), e (2 * (31-j)+1) (by omega),
    and_self]

private theorem lt_extend (x y : BitVec 32) (other : Nat → Bool) (j : Nat) :
    lt j (extend x y other) = lt j (env x y) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨ex, ey⟩ := xy_extend x y other j
    simp only [lt, disj_eval, a, n, ex, ey, ih]

theorem decoded_any (out : Nat → S) (h : ∀ j, j < 32 → out j = R j)
    (x y : BitVec 32) (other : Nat → Bool) :
    wordAt out (extend x y other) = PicoMax.expected x y := by
  rw [← decoded out h x y]
  unfold wordAt
  congr 1
  apply List.map_congr_left
  intro j hj
  obtain ⟨ex, ey⟩ := xy_extend x y other j
  rw [h j (List.mem_range.mp hj)]
  simp only [R, disj_eval, a, n, lt_extend, ex, ey]

theorem observed_any (out : Nat → S) (h : ∀ j, j < 32 → out j = R j)
    (x y : BitVec 32) (other : Nat → Bool) (seed : Nat) (s : State) :
    Correct CBigger.image (enter 0x80010000 (PicoMax.loaded x).toNat
      (PicoMax.loaded y).toNat seed s) (wordAt out (extend x y other)).toNat := by
  rw [decoded_any out h]
  exact PicoMax.store_spec x y seed s


/-- A right-nested conjunction in increasing bit order. Every result bit
requires a proof; the default value for absent bits is the zero signal. -/
def checkFrom (out : List S) (start : Nat) : Nat → Prop
  | 0 => True
  | count+1 => (out[start]?).getD z = R start ∧ checkFrom out (start+1) count

private theorem checkFrom_sound (out : List S) (start count : Nat)
    (h : checkFrom out start count) (j : Nat) (hj : j < count) :
    (out[start+j]?).getD z = R (start+j) := by
  induction count generalizing start j with
  | zero => omega
  | succ count ih =>
    rw [checkFrom] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      rw [show start + j.succ = start + 1 + j by omega]
      exact ih (start+1) h.2 j (by omega)

theorem checkedList (out : List S) (ok : S)
    (h : ok = o ∧ checkFrom out 0 32)
    (x y : BitVec 32) (other : Nat → Bool) (seed : Nat) (s : State) :
    ok (extend x y other) = true ∧
    Correct CBigger.image (enter 0x80010000 (PicoMax.loaded x).toNat
      (PicoMax.loaded y).toNat seed s)
      (wordAt (fun j => (out[j]?).getD z) (extend x y other)).toNat := by
  refine ⟨by rw [h.1]; rfl, observed_any _ ?_ x y other seed s⟩
  intro j hj
  simpa only [Nat.zero_add] using checkFrom_sound out 0 32 h.2 j hj

#print axioms checkedList
#print axioms observed_any
#print axioms R_eq
#print axioms observed
end KernelAIG
