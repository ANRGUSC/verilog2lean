import Verilog2Lean.Refute
import Verilog2Lean.Trie
import Verilog2Lean.Netlist

/-!
Clauses for circuit expressions.

`blast` names the internal bits of an expression with consecutive variables. It
adds the clauses that define them to a list and passes one literal for each
result bit to its continuation. `mean` says which value each variable has in a
real evaluation. `blast_sound` shows that these values satisfy the clauses and
that the literals equal the result. Division, remainder and a wide product of
two variables get free result variables, so nothing is claimed about them.

Like `Refute`, this is written for reduction in the kernel.
-/
namespace Verilog2Lean.Blast
open Circuit Refute

abbrev Bits := List Nat

def Sat (v : Valuation) (cs : List Clause) : Prop := ∀ c ∈ cs, c.Holds v

theorem Sat.cons {v : Valuation} {c : Clause} {cs : List Clause} (h : c.Holds v) (t : Sat v cs) : Sat v (c :: cs) := by
  intro d m
  rcases List.mem_cons.mp m with e | e
  · subst e; exact h
  · exact t d e

theorem force_true {n : Nat} {k : Nat → Bool} (h : force n k = true) : k n = true := by rwa [force_eq] at h

/-! ## Gates

Each gate takes a variable, its operands, the clauses so far, and a continuation
for the result literal and the new clauses. -/

abbrev Kont := Nat → List Clause → Bool

noncomputable def gAnd (o a b : Nat) (acc : List Clause) (k : Kont) : Bool :=
  test (Nat.ble a 65) (test (Nat.beq a 64) (k 64 acc) (k b acc)) <|
  test (Nat.ble b 65) (test (Nat.beq b 64) (k 64 acc) (k a acc)) <|
  test (Nat.beq a b) (k a acc) <|
  force (Nat.mul 2 o) fun p => k p (.two (Nat.succ p) a :: .two (Nat.succ p) b :: .tri p (Nat.xor a 1) (Nat.xor b 1) :: acc)

noncomputable def gXor (o a b : Nat) (acc : List Clause) (k : Kont) : Bool :=
  test (Nat.ble a 65) (test (Nat.beq a 64) (k b acc) (k (Nat.xor b 1) acc)) <|
  test (Nat.ble b 65) (test (Nat.beq b 64) (k a acc) (k (Nat.xor a 1) acc)) <|
  test (Nat.beq a b) (k 64 acc) <|
  force (Nat.mul 2 o) fun p => k p (.tri (Nat.succ p) a b :: .tri (Nat.succ p) (Nat.xor a 1) (Nat.xor b 1) ::
    .tri p (Nat.xor a 1) b :: .tri p a (Nat.xor b 1) :: acc)

noncomputable def gOr (o a b : Nat) (acc : List Clause) (k : Kont) : Bool :=
  test (Nat.ble a 65) (test (Nat.beq a 64) (k b acc) (k 65 acc)) <|
  test (Nat.ble b 65) (test (Nat.beq b 64) (k a acc) (k 65 acc)) <|
  test (Nat.beq a b) (k a acc) <|
  force (Nat.mul 2 o) fun p => k p (.two p (Nat.xor a 1) :: .two p (Nat.xor b 1) :: .tri (Nat.succ p) a b :: acc)

/-- `s ? a : b` -/
noncomputable def gMux (s o a b : Nat) (acc : List Clause) (k : Kont) : Bool :=
  test (Nat.ble s 65) (test (Nat.beq s 64) (k b acc) (k a acc)) <|
  test (Nat.beq a b) (k a acc) <|
  force (Nat.mul 2 o) fun p => k p (.tri p (Nat.xor s 1) (Nat.xor a 1) :: .tri (Nat.succ p) (Nat.xor s 1) a ::
    .tri p s (Nat.xor b 1) :: .tri (Nat.succ p) s b :: .tri p (Nat.xor a 1) (Nat.xor b 1) :: .tri (Nat.succ p) a b :: acc)

noncomputable def gMaj (o a b c : Nat) (acc : List Clause) (k : Kont) : Bool :=
  test (Nat.beq a b) (k a acc) <| test (Nat.beq a c) (k a acc) <| test (Nat.beq b c) (k b acc) <|
  force (Nat.mul 2 o) fun p => k p (.tri p (Nat.xor a 1) (Nat.xor b 1) :: .tri p (Nat.xor a 1) (Nat.xor c 1) ::
    .tri p (Nat.xor b 1) (Nat.xor c 1) :: .tri (Nat.succ p) a b :: .tri (Nat.succ p) a c :: .tri (Nat.succ p) b c :: acc)

/-- The continuation got a literal for the value, with true clauses. -/
def Yields (v : Valuation) (acc : List Clause) (k : Kont) (b : Bool) : Prop :=
  ∃ l acc', k l acc' = true ∧ Is v l b ∧ (Sat v acc → Sat v acc')

section Gates
variable {v : Valuation} (zero : v 32 = false)

theorem fresh_pos {o : Nat} {x : Bool} (big : 32 ≤ o) (h : v o = x) : Is v (Nat.mul 2 o) x := by
  have a : Nat.mul 2 o = 2 * o := rfl
  have b : 2*o/2 = o := by omega
  have c : 2*o%2 = 0 := by omega
  exact ⟨by omega, by rw [a, lit, b, c, h]; simp⟩

theorem fresh_neg {o : Nat} {x : Bool} (big : 32 ≤ o) (h : v o = x) : Is v (Nat.succ (Nat.mul 2 o)) (!x) := by
  have a : Nat.succ (Nat.mul 2 o) = 2 * o + 1 := rfl
  have b : (2*o+1)/2 = o := by omega
  have c : (2*o+1)%2 = 1 := by omega
  exact ⟨by omega, by rw [a, lit, b, c, h]; simp⟩

include zero

theorem is_false : Is v 64 false := ⟨by omega, by simp [lit, zero]⟩
theorem is_true : Is v 65 true := ⟨by omega, by simp [lit, zero]⟩

/-- A literal up to 65 is a constant. -/
theorem low_const {a : Nat} {x : Bool} (h : Is v a x) (low : a ≤ 65) : (a = 64 ∧ x = false) ∨ (a ≠ 64 ∧ x = true) := by
  have := h.1
  rcases (by omega : a = 64 ∨ a = 65) with e | e
  · subst e; exact .inl ⟨rfl, by rw [← h.2]; exact (is_false zero).2⟩
  · subst e; exact .inr ⟨by omega, by rw [← h.2]; exact (is_true zero).2⟩

variable {o a b c : Nat} {x y z : Bool} {acc : List Clause} {k : Kont}

theorem gAnd_sound (h : gAnd o a b acc k = true) (big : 32 ≤ o) (ha : Is v a x) (hb : Is v b y)
    (ho : v o = (x && y)) : Yields v acc k (x && y) := by
  simp only [gAnd, test_eq, force_eq, beq_iff, ble_iff] at h
  split at h
  · next low =>
    rcases low_const zero ha low with ⟨e, f⟩ | ⟨e, f⟩
    · rw [ite_eq_left e] at h; subst f; exact ⟨_, _, h, is_false zero, id⟩
    · rw [ite_eq_right e] at h; subst f; exact ⟨_, _, h, by simpa using hb, id⟩
  split at h
  · next low =>
    rcases low_const zero hb low with ⟨e, f⟩ | ⟨e, f⟩
    · rw [ite_eq_left e] at h; subst f; exact ⟨_, _, h, by simpa using is_false zero, id⟩
    · rw [ite_eq_right e] at h; subst f; exact ⟨_, _, h, by simpa using ha, id⟩
  split at h
  · next e => subst e; have := ha.2.symm.trans hb.2; subst this; exact ⟨_, _, h, by simpa using ha, id⟩
  have P := fresh_pos big ho
  have N := fresh_neg big ho
  refine ⟨_, _, h, P, fun s => .cons ?_ (.cons ?_ (.cons ?_ s))⟩ <;>
    simp only [Clause.Holds, Is, P.1, N.1, ha.1, hb.1, (Is.flip ha).1, (Is.flip hb).1, P.2, N.2, ha.2, hb.2, (Is.flip ha).2, (Is.flip hb).2, true_and] <;>
    cases x <;> cases y <;> decide

theorem gXor_sound (h : gXor o a b acc k = true) (big : 32 ≤ o) (ha : Is v a x) (hb : Is v b y)
    (ho : v o = (x ^^ y)) : Yields v acc k (x ^^ y) := by
  simp only [gXor, test_eq, force_eq, beq_iff, ble_iff] at h
  split at h
  · next low =>
    rcases low_const zero ha low with ⟨e, f⟩ | ⟨e, f⟩
    · rw [ite_eq_left e] at h; subst f; exact ⟨_, _, h, by simpa using hb, id⟩
    · rw [ite_eq_right e] at h; subst f; exact ⟨_, _, h, by simpa using hb.flip, id⟩
  split at h
  · next low =>
    rcases low_const zero hb low with ⟨e, f⟩ | ⟨e, f⟩
    · rw [ite_eq_left e] at h; subst f; exact ⟨_, _, h, by simpa using ha, id⟩
    · rw [ite_eq_right e] at h; subst f; exact ⟨_, _, h, by simpa using ha.flip, id⟩
  split at h
  · next e => subst e; have := ha.2.symm.trans hb.2; subst this; exact ⟨_, _, h, by simpa using is_false zero, id⟩
  have P := fresh_pos big ho
  have N := fresh_neg big ho
  refine ⟨_, _, h, P, fun s => .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ s)))⟩ <;>
    simp only [Clause.Holds, Is, P.1, N.1, ha.1, hb.1, (Is.flip ha).1, (Is.flip hb).1, P.2, N.2, ha.2, hb.2, (Is.flip ha).2, (Is.flip hb).2, true_and] <;>
    cases x <;> cases y <;> decide

theorem gOr_sound (h : gOr o a b acc k = true) (big : 32 ≤ o) (ha : Is v a x) (hb : Is v b y)
    (ho : v o = (x || y)) : Yields v acc k (x || y) := by
  simp only [gOr, test_eq, force_eq, beq_iff, ble_iff] at h
  split at h
  · next low =>
    rcases low_const zero ha low with ⟨e, f⟩ | ⟨e, f⟩
    · rw [ite_eq_left e] at h; subst f; exact ⟨_, _, h, by simpa using hb, id⟩
    · rw [ite_eq_right e] at h; subst f; exact ⟨_, _, h, is_true zero, id⟩
  split at h
  · next low =>
    rcases low_const zero hb low with ⟨e, f⟩ | ⟨e, f⟩
    · rw [ite_eq_left e] at h; subst f; exact ⟨_, _, h, by simpa using ha, id⟩
    · rw [ite_eq_right e] at h; subst f; exact ⟨_, _, h, by simpa using is_true zero, id⟩
  split at h
  · next e => subst e; have := ha.2.symm.trans hb.2; subst this; exact ⟨_, _, h, by simpa using ha, id⟩
  have P := fresh_pos big ho
  have N := fresh_neg big ho
  refine ⟨_, _, h, P, fun s => .cons ?_ (.cons ?_ (.cons ?_ s))⟩ <;>
    simp only [Clause.Holds, Is, P.1, N.1, ha.1, hb.1, (Is.flip ha).1, (Is.flip hb).1, P.2, N.2, ha.2, hb.2, (Is.flip ha).2, (Is.flip hb).2, true_and] <;>
    cases x <;> cases y <;> decide

theorem gMux_sound {s : Nat} (h : gMux s o a b acc k = true) (big : 32 ≤ o) (hs : Is v s z) (ha : Is v a x)
    (hb : Is v b y) (ho : v o = if z then x else y) : Yields v acc k (if z then x else y) := by
  simp only [gMux, test_eq, force_eq, beq_iff, ble_iff] at h
  split at h
  · next low =>
    rcases low_const zero hs low with ⟨e, f⟩ | ⟨e, f⟩
    · rw [ite_eq_left e] at h; subst f; exact ⟨_, _, h, by simpa using hb, id⟩
    · rw [ite_eq_right e] at h; subst f; exact ⟨_, _, h, by simpa using ha, id⟩
  split at h
  · next e => subst e; have := ha.2.symm.trans hb.2; subst this; exact ⟨_, _, h, by simpa using ha, id⟩
  have P := fresh_pos big ho
  have N := fresh_neg big ho
  refine ⟨_, _, h, P, fun s => .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
      (.cons ?_ (.cons ?_ s)))))⟩ <;>
    simp only [Clause.Holds, Is, P.1, N.1, ha.1, hb.1, hs.1, (Is.flip ha).1, (Is.flip hb).1, (Is.flip hs).1, P.2, N.2, ha.2, hb.2, hs.2,
      (Is.flip ha).2, (Is.flip hb).2, (Is.flip hs).2, true_and] <;>
    cases z <;> cases x <;> cases y <;> decide

omit zero in
theorem gMaj_sound (h : gMaj o a b c acc k = true) (big : 32 ≤ o) (ha : Is v a x) (hb : Is v b y)
    (hc : Is v c z) (ho : v o = Bool.atLeastTwo x y z) : Yields v acc k (Bool.atLeastTwo x y z) := by
  simp only [gMaj, test_eq, force_eq, beq_iff] at h
  split at h
  · next e =>
    subst e; have := ha.2.symm.trans hb.2; subst this
    exact ⟨_, _, h, ⟨ha.1, by rw [ha.2]; cases x <;> cases z <;> rfl⟩, id⟩
  split at h
  · next e =>
    subst e; have := ha.2.symm.trans hc.2; subst this
    exact ⟨_, _, h, ⟨ha.1, by rw [ha.2]; cases x <;> cases y <;> rfl⟩, id⟩
  split at h
  · next e =>
    subst e; have := hb.2.symm.trans hc.2; subst this
    exact ⟨_, _, h, ⟨hb.1, by rw [hb.2]; cases x <;> cases y <;> rfl⟩, id⟩
  have P := fresh_pos big ho
  have N := fresh_neg big ho
  refine ⟨_, _, h, P, fun s => .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
      (.cons ?_ (.cons ?_ s)))))⟩ <;>
    simp only [Clause.Holds, Is, P.1, N.1, ha.1, hb.1, hc.1, (Is.flip ha).1, (Is.flip hb).1, (Is.flip hc).1, P.2, N.2, ha.2, hb.2, hc.2,
      (Is.flip ha).2, (Is.flip hb).2, (Is.flip hc).2, true_and] <;>
    cases x <;> cases y <;> cases z <;> decide

end Gates

/-! ## Words

A word is a list of literals, lowest bit first. `Lits v l f` says that literal i has the
value f i. -/

def Lits (v : Valuation) : Bits → (Nat → Bool) → Prop
  | [], _ => True
  | a :: l, f => Is v a (f 0) ∧ Lits v l (fun i => f (i+1))

theorem Lits.congr {v : Valuation} {l : Bits} {f g : Nat → Bool} (h : Lits v l f) (e : ∀ i, i < l.length → f i = g i) :
    Lits v l g := by
  induction l generalizing f g with
  | nil => trivial
  | cons a l ih =>
    exact ⟨by rw [← e 0 (Nat.succ_pos _)]; exact h.1, ih h.2 fun i hi => e (i+1) (Nat.succ_lt_succ hi)⟩

/-- The literals give the word. -/
def Rep (v : Valuation) (x : BitVec w) (l : Bits) : Prop := l.length = w ∧ Lits v l x.getLsbD

abbrev Word := Bits → List Clause → Bool

/-- Apply a gate to each pair of bits. A missing second bit is `d`. -/
noncomputable def zip (g : Nat → Nat → Nat → List Clause → Kont → Bool) (d : Nat) (a : Bits) :
    Bits → Nat → List Clause → Word → Bool :=
  @List.rec Nat (fun _ => Bits → Nat → List Clause → Word → Bool) (fun _ _ acc k => k [] acc)
    (fun x _ ih b o acc k => @List.rec Nat (fun _ => Bool)
      (g o x d acc fun l acc => force (Nat.succ o) fun o => ih [] o acc fun r acc => k (l :: r) acc)
      (fun y b _ => g o x y acc fun l acc => force (Nat.succ o) fun o => ih b o acc fun r acc => k (l :: r) acc) b) a

/-- Literals of b, or d beyond its end. -/
def Pads (v : Valuation) (d : Nat) (b : Bits) (n : Nat) (f : Nat → Bool) : Prop := ∀ i, i < n → Is v (b.getD i d) (f i)

theorem Lits.pads {v : Valuation} {l : Bits} {f : Nat → Bool} (h : Lits v l f) (d : Nat) : Pads v d l l.length f := by
  induction l generalizing f with
  | nil => intro i hi; cases hi
  | cons a l ih =>
    intro i hi
    cases i with
    | zero => exact h.1
    | succ i => simpa using ih h.2 i (Nat.lt_of_succ_lt_succ hi)

theorem Pads.lits {v : Valuation} {d : Nat} {l : Bits} {f : Nat → Bool} (h : Pads v d l l.length f) : Lits v l f := by
  induction l generalizing f with
  | nil => trivial
  | cons a l ih =>
    exact ⟨by simpa using h 0 (Nat.succ_pos _), ih fun i hi => by simpa using h (i+1) (Nat.succ_lt_succ hi)⟩

theorem zip_sound {v : Valuation} {g : Nat → Nat → Nat → List Clause → Kont → Bool} {m : Bool → Bool → Bool}
    (gs : ∀ o a b acc k x y, g o a b acc k = true → 32 ≤ o → Is v a x → Is v b y → v o = m x y → Yields v acc k (m x y))
    {d : Nat} (a b : Bits) (o : Nat) (acc : List Clause) (k : Word) (h : zip g d a b o acc k = true) (big : 32 ≤ o)
    {x y : Nat → Bool} (ha : Lits v a x) (hb : Pads v d b a.length y)
    (own : ∀ i, i < a.length → v (o + i) = m (x i) (y i)) :
    ∃ r acc', k r acc' = true ∧ r.length = a.length ∧ Lits v r (fun i => m (x i) (y i)) ∧ (Sat v acc → Sat v acc') := by
  induction a generalizing b o acc k x y with
  | nil => exact ⟨[], acc, h, rfl, trivial, id⟩
  | cons p a ih =>
    have step : ∀ (q : Nat) (b' : Bits), Is v q (y 0) → Pads v d b' a.length (fun i => y (i+1)) →
        (g o p q acc fun l acc => force (Nat.succ o) fun o => zip g d a b' o acc fun r acc => k (l :: r) acc) = true →
        ∃ r acc', k r acc' = true ∧ r.length = (p :: a).length ∧ Lits v r (fun i => m (x i) (y i)) ∧
          (Sat v acc → Sat v acc') := by
      intro q b' hq hb' h
      obtain ⟨l, acc₁, h, hl, s₁⟩ := gs _ _ _ _ _ _ _ h big ha.1 hq (own 0 (Nat.succ_pos _))
      replace h := force_true h
      obtain ⟨r, acc₂, h, n, hr, s₂⟩ := ih b' _ _ _ h (by omega) ha.2 hb' (fun i hi => by
        have := own (i+1) (Nat.succ_lt_succ hi)
        rw [← this]; congr 1; omega)
      exact ⟨l :: r, acc₂, h, by simp [n], ⟨hl, hr⟩, fun s => s₂ (s₁ s)⟩
    cases b with
    | nil => exact step d [] (by simpa using hb 0 (Nat.succ_pos _)) (fun i hi => by simpa using hb (i+1) (Nat.succ_lt_succ hi)) h
    | cons q b => exact step q b (by simpa using hb 0 (Nat.succ_pos _)) (fun i hi => by simpa using hb (i+1) (Nat.succ_lt_succ hi)) h

noncomputable def mapFlip (a : Bits) : Bits := @List.rec Nat (fun _ => Bits) [] (fun x _ ih => Nat.xor x 1 :: ih) a

theorem mapFlip_length (a : Bits) : (mapFlip a).length = a.length := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (· + 1) ih

theorem mapFlip_lits {v : Valuation} {a : Bits} {f : Nat → Bool} (h : Lits v a f) : Lits v (mapFlip a) (fun i => !f i) := by
  induction a generalizing f with
  | nil => trivial
  | cons x a ih => exact ⟨h.1.flip, ih h.2⟩

noncomputable def drop (a : Bits) : Nat → Bits :=
  @List.rec Nat (fun _ => Nat → Bits) (fun _ => []) (fun x a ih n => @Nat.rec (fun _ => Bits) (x :: a) (fun m _ => ih m) n) a

theorem drop_eq (a : Bits) (n : Nat) : drop a n = a.drop n := by
  induction a generalizing n with
  | nil => cases n <;> rfl
  | cons x a ih => cases n with
    | zero => rfl
    | succ n => exact ih n

/-- The first w literals, with d after the end. -/
noncomputable def take (d : Nat) (w : Nat) : Bits → Bits :=
  @Nat.rec (fun _ => Bits → Bits) (fun _ => [])
    (fun _ ih a => @List.rec Nat (fun _ => Bits) (d :: ih []) (fun x a _ => x :: ih a) a) w

theorem take_spec (d w : Nat) (a : Bits) : (take d w a).length = w ∧ ∀ i, i < w → (take d w a).getD i d = a.getD i d := by
  induction w generalizing a with
  | zero => exact ⟨rfl, fun i h => by cases h⟩
  | succ w ih =>
    cases a with
    | nil =>
      refine ⟨congrArg (· + 1) (ih []).1, fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i => exact (ih []).2 i (Nat.lt_of_succ_lt_succ hi)
    | cons x a =>
      refine ⟨congrArg (· + 1) (ih a).1, fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i => exact (ih a).2 i (Nat.lt_of_succ_lt_succ hi)

noncomputable def zeros (n : Nat) (a : Bits) : Bits := @Nat.rec (fun _ => Bits) a (fun _ ih => 64 :: ih) n

theorem zeros_getD (n : Nat) (a : Bits) (i d : Nat) :
    (zeros n a).getD i d = if i < n then 64 else a.getD (i - n) d := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    change (64 :: zeros n a).getD i d = _
    cases i with
    | zero => simp
    | succ i =>
      change (zeros n a).getD i d = _
      rw [ih, Nat.add_sub_add_right]; simp only [Nat.add_lt_add_iff_right]

/-- The last literal, or false. -/
noncomputable def last (a : Bits) : Nat := @List.rec Nat (fun _ => Nat → Nat) (fun d => d) (fun x _ ih _ => ih x) a 64

theorem last_lits {v : Valuation} (zero : v 32 = false) {a : Bits} {f : Nat → Bool} (h : Lits v a f) :
    Is v (last a) (if a.length = 0 then false else f (a.length - 1)) := by
  have key : ∀ (a : Bits) (d : Nat) (f : Nat → Bool), Lits v a f → a ≠ [] →
      Is v (@List.rec Nat (fun _ => Nat → Nat) (fun d => d) (fun x _ ih _ => ih x) a d) (f (a.length - 1)) := by
    intro a
    induction a with
    | nil => intro _ _ _ h; exact absurd rfl h
    | cons x a ih =>
      intro d f h _
      cases a with
      | nil => exact h.1
      | cons y a => simpa using ih x _ h.2 (by simp)
  cases a with
  | nil => exact is_false zero
  | cons x a => rw [ite_eq_right (by simp)]; exact key _ 64 _ h (by simp)

noncomputable def constant (w : Nat) : Nat → Bits :=
  @Nat.rec (fun _ => Nat → Bits) (fun _ => []) (fun _ ih n => Nat.lor 64 (Nat.land n 1) :: ih (Nat.shiftRight n 1)) w

theorem constant_lits {v : Valuation} (zero : v 32 = false) (w n : Nat) :
    (constant w n).length = w ∧ Lits v (constant w n) n.testBit := by
  induction w generalizing n with
  | zero => exact ⟨rfl, trivial⟩
  | succ w ih =>
    obtain ⟨l, h⟩ := ih (n >>> 1)
    refine ⟨congrArg (· + 1) l, ?_, h.congr fun i _ => ?_⟩
    · have : Nat.lor 64 (Nat.land n 1) = if n.testBit 0 then 65 else 64 := by
        rw [lor_eq, land_eq, Nat.and_one_is_mod, Nat.testBit_zero]
        rcases Nat.mod_two_eq_zero_or_one n with e | e <;> simp [e]
      rw [this]
      cases n.testBit 0
      · exact is_false zero
      · exact is_true zero
    · rw [Nat.testBit_shiftRight, Nat.add_comm]

/-- Fresh literals from variable o on. -/
noncomputable def fresh (w : Nat) : Nat → Bits :=
  @Nat.rec (fun _ => Nat → Bits) (fun _ => []) (fun _ ih o => Nat.mul 2 o :: ih (Nat.succ o)) w

theorem fresh_lits {v : Valuation} (w o : Nat) (big : 32 ≤ o) :
    (fresh w o).length = w ∧ Lits v (fresh w o) (fun i => v (o + i)) := by
  induction w generalizing o with
  | zero => exact ⟨rfl, trivial⟩
  | succ w ih =>
    obtain ⟨l, h⟩ := ih (o+1) (by omega)
    exact ⟨congrArg (· + 1) l, fresh_pos big rfl, h.congr fun i _ => by congr 1; omega⟩

theorem append_lits {v : Valuation} {a b : Bits} {f : Nat → Bool} (ha : Lits v a f)
    (hb : Lits v b (fun i => f (a.length + i))) : Lits v (append a b) f := by
  rw [append_eq]
  induction a generalizing f with
  | nil => exact hb.congr fun i _ => by simp
  | cons x a ih =>
    exact ⟨ha.1, ih ha.2 (hb.congr fun i _ => by congr 1; simp only [List.length_cons]; omega)⟩

/-! ## Arithmetic -/

/-- Sum bits. Three variables for each bit: half sum, sum and carry. -/
noncomputable def add (a : Bits) : Bits → Nat → Nat → List Clause → Word → Bool :=
  @List.rec Nat (fun _ => Bits → Nat → Nat → List Clause → Word → Bool) (fun _ _ _ acc k => k [] acc)
    (fun x _ ih b c o acc k => @List.rec Nat (fun _ => Bool) false (fun y b _ =>
      gXor o x y acc fun h acc => gXor (Nat.add o 1) h c acc fun s acc => gMaj (Nat.add o 2) x y c acc fun c acc =>
      force (Nat.add o 3) fun o => ih b c o acc fun r acc => k (s :: r) acc) b) a

/-- Meaning of the variables of an adder. -/
def sumMean (x y : BitVec w) (c : Bool) (i : Nat) : Bool :=
  let k := i / 3
  if i % 3 = 0 then x.getLsbD k ^^ y.getLsbD k
  else if i % 3 = 1 then (x.getLsbD k ^^ y.getLsbD k) ^^ BitVec.carry k x y c
  else BitVec.carry (k+1) x y c

theorem add_sound {v : Valuation} (zero : v 32 = false) {x y : BitVec w} {c : Bool} (a b : Bits) (j cl o : Nat)
    (acc : List Clause) (k : Word) (h : add a b cl o acc k = true) (big : 32 ≤ o) (n : j + a.length = w)
    (ha : Lits v a (fun i => x.getLsbD (j+i))) (hb : Lits v b (fun i => y.getLsbD (j+i)))
    (hc : Is v cl (BitVec.carry j x y c))
    (own : ∀ i, i < 3 * a.length → v (o + i) = sumMean x y c (3*j + i)) :
    ∃ r acc', k r acc' = true ∧ r.length = a.length ∧
      Lits v r (fun i => (x.getLsbD (j+i) ^^ y.getLsbD (j+i)) ^^ BitVec.carry (j+i) x y c) ∧ (Sat v acc → Sat v acc') := by
  induction a generalizing b j cl o acc k with
  | nil => exact ⟨[], acc, h, rfl, trivial, id⟩
  | cons p a ih =>
    cases b with
    | nil => cases h
    | cons q b =>
      change (gXor o p q acc fun h acc => gXor (Nat.add o 1) h cl acc fun s acc => gMaj (Nat.add o 2) p q cl acc fun c acc =>
        force (Nat.add o 3) fun o => add a b c o acc fun r acc => k (s :: r) acc) = true at h
      rw [List.length_cons] at n own
      have a₀ : Is v p (x.getLsbD j) := ha.1
      have b₀ : Is v q (y.getLsbD j) := hb.1
      have m0 : v o = (x.getLsbD j ^^ y.getLsbD j) := by
        have := own 0 (by omega)
        have p : (3*j+0)/3 = j := by omega
        have q : (3*j+0)%3 = 0 := by omega
        simpa [sumMean, p, q] using this
      have m1 : v (o+1) = ((x.getLsbD j ^^ y.getLsbD j) ^^ BitVec.carry j x y c) := by
        have := own 1 (by omega)
        have p : (3*j+1)/3 = j := by omega
        have q : (3*j+1)%3 = 1 := by omega
        simpa [sumMean, p, q] using this
      have m2 : v (o+2) = BitVec.carry (j+1) x y c := by
        have := own 2 (by omega)
        have p : (3*j+2)/3 = j := by omega
        have q : (3*j+2)%3 = 2 := by omega
        simpa [sumMean, p, q] using this
      obtain ⟨l₁, acc₁, h, i₁, s₁⟩ := gXor_sound zero h big a₀ b₀ m0
      obtain ⟨l₂, acc₂, h, i₂, s₂⟩ := gXor_sound zero h (by change 32 ≤ o+1; omega) i₁ hc m1
      obtain ⟨l₃, acc₃, h, i₃, s₃⟩ := gMaj_sound h (by change 32 ≤ o+2; omega) a₀ b₀ hc
        (by rw [← BitVec.carry_succ]; exact m2)
      replace i₃ : Is v l₃ (BitVec.carry (j+1) x y c) := by rw [BitVec.carry_succ]; exact i₃
      replace h := force_true h
      have e : ∀ i, j + 1 + i = j + (i + 1) := by intro i; omega
      obtain ⟨r, acc₄, h, l, t, s₄⟩ := ih b (j+1) l₃ (o+3) acc₃ _ h (by omega) (by omega)
        (ha.2.congr fun i _ => by rw [e]) (hb.2.congr fun i _ => by rw [e]) i₃ (fun i hi => by
          have := own (i+3) (by omega)
          have e₁ : o + 3 + i = o + (i + 3) := by omega
          have e₂ : 3 * (j+1) + i = 3 * j + (i + 3) := by omega
          rw [e₁, e₂, this])
      exact ⟨l₂ :: r, acc₄, h, by simp [l], ⟨i₂, t.congr fun i _ => by rw [e]⟩, fun s => s₄ (s₃ (s₂ (s₁ s)))⟩

/-- The carry out of a sum. One variable for each bit. -/
noncomputable def carry (a : Bits) : Bits → Nat → Nat → List Clause → Kont → Bool :=
  @List.rec Nat (fun _ => Bits → Nat → Nat → List Clause → Kont → Bool) (fun _ c _ acc k => k c acc)
    (fun x _ ih b c o acc k => @List.rec Nat (fun _ => Bool) false (fun y b _ =>
      gMaj o x y c acc fun c acc => force (Nat.succ o) fun o => ih b c o acc k) b) a

theorem carry_sound {v : Valuation} {x y : BitVec w} {c : Bool} (a b : Bits) (j cl o : Nat)
    (acc : List Clause) (k : Kont) (h : carry a b cl o acc k = true) (big : 32 ≤ o) (n : j + a.length = w)
    (ha : Lits v a (fun i => x.getLsbD (j+i))) (hb : Lits v b (fun i => y.getLsbD (j+i)))
    (hc : Is v cl (BitVec.carry j x y c))
    (own : ∀ i, i < a.length → v (o + i) = BitVec.carry (j + i + 1) x y c) :
    Yields v acc k (BitVec.carry w x y c) := by
  induction a generalizing b j cl o acc with
  | nil => simp only [List.length_nil, Nat.add_zero] at n; subst n; exact ⟨cl, acc, h, hc, id⟩
  | cons p a ih =>
    cases b with
    | nil => cases h
    | cons q b =>
      change (gMaj o p q cl acc fun c acc => force (Nat.succ o) fun o => carry a b c o acc k) = true at h
      rw [List.length_cons] at n own
      have a₀ : Is v p (x.getLsbD j) := ha.1
      have b₀ : Is v q (y.getLsbD j) := hb.1
      obtain ⟨l₃, acc₃, h, i₃, s₃⟩ := gMaj_sound h big a₀ b₀ hc
        (by rw [← BitVec.carry_succ]; exact own 0 (by omega))
      replace i₃ : Is v l₃ (BitVec.carry (j+1) x y c) := by rw [BitVec.carry_succ]; exact i₃
      replace h := force_true h
      have e : ∀ i, j + 1 + i = j + (i + 1) := by intro i; omega
      obtain ⟨r, acc₄, h, t, s₄⟩ := ih b (j+1) l₃ (o+1) acc₃ h (by omega) (by omega)
        (ha.2.congr fun i _ => by rw [e]) (hb.2.congr fun i _ => by rw [e]) i₃ (fun i hi => by
          have := own (i+1) (by omega)
          have e₁ : o + 1 + i = o + (i + 1) := by omega
          rw [e₁, this, e])
      exact ⟨r, acc₄, h, t, fun s => s₄ (s₃ s)⟩

/-- Equality. Two variables for each bit. -/
noncomputable def same (a : Bits) : Bits → Nat → Nat → List Clause → Kont → Bool :=
  @List.rec Nat (fun _ => Bits → Nat → Nat → List Clause → Kont → Bool) (fun _ c _ acc k => k c acc)
    (fun x _ ih b c o acc k => @List.rec Nat (fun _ => Bool) false (fun y b _ =>
      gXor o x y acc fun d acc => gAnd (Nat.succ o) c (Nat.xor d 1) acc fun c acc =>
      force (Nat.add o 2) fun o => ih b c o acc k) b) a

def alike (x y : BitVec w) (n : Nat) : Bool := decide (∀ k, k < n → x.getLsbD k = y.getLsbD k)

def sameMean (x y : BitVec w) (i : Nat) : Bool :=
  if i % 2 = 0 then x.getLsbD (i/2) ^^ y.getLsbD (i/2) else alike x y (i/2 + 1)

theorem alike_succ (x y : BitVec w) (n : Nat) :
    alike x y (n+1) = (alike x y n && !(x.getLsbD n ^^ y.getLsbD n)) := by
  unfold alike
  rw [Bool.eq_iff_iff]
  have same : ∀ p q : Bool, (p ^^ q) = false ↔ p = q := by decide
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', same]
  constructor
  · exact fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩
  · intro ⟨t, h⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with g | g
    · exact t k g
    · subst g; exact h

theorem same_sound {v : Valuation} (zero : v 32 = false) {x y : BitVec w} (a b : Bits) (j cl o : Nat)
    (acc : List Clause) (k : Kont) (h : same a b cl o acc k = true) (big : 32 ≤ o) (n : j + a.length = w)
    (ha : Lits v a (fun i => x.getLsbD (j+i))) (hb : Lits v b (fun i => y.getLsbD (j+i)))
    (hc : Is v cl (alike x y j)) (own : ∀ i, i < 2 * a.length → v (o + i) = sameMean x y (2*j + i)) :
    Yields v acc k (alike x y w) := by
  induction a generalizing b j cl o acc with
  | nil => simp only [List.length_nil, Nat.add_zero] at n; subst n; exact ⟨cl, acc, h, hc, id⟩
  | cons p a ih =>
    cases b with
    | nil => cases h
    | cons q b =>
      change (gXor o p q acc fun d acc => gAnd (Nat.succ o) cl (Nat.xor d 1) acc fun c acc =>
        force (Nat.add o 2) fun o => same a b c o acc k) = true at h
      rw [List.length_cons] at n own
      have a₀ : Is v p (x.getLsbD j) := ha.1
      have b₀ : Is v q (y.getLsbD j) := hb.1
      have m0 : v o = (x.getLsbD j ^^ y.getLsbD j) := by
        have := own 0 (by omega)
        have p : (2*j+0)/2 = j := by omega
        have q : (2*j+0)%2 = 0 := by omega
        simpa [sameMean, p, q] using this
      have m1 : v (o+1) = alike x y (j+1) := by
        have := own 1 (by omega)
        have p : (2*j+1)/2 = j := by omega
        have q : (2*j+1)%2 = 1 := by omega
        simpa [sameMean, p, q] using this
      obtain ⟨l₁, acc₁, h, i₁, s₁⟩ := gXor_sound zero h big a₀ b₀ m0
      obtain ⟨l₂, acc₂, h, i₂, s₂⟩ := gAnd_sound zero h (by omega) hc i₁.flip
        (by rw [← alike_succ]; exact m1)
      replace i₂ : Is v l₂ (alike x y (j+1)) := by rw [alike_succ]; exact i₂
      replace h := force_true h
      have e : ∀ i, j + 1 + i = j + (i + 1) := by intro i; omega
      obtain ⟨r, acc₄, h, t, s₄⟩ := ih b (j+1) l₂ (o+2) acc₂ h (by omega) (by omega)
        (ha.2.congr fun i _ => by rw [e]) (hb.2.congr fun i _ => by rw [e]) i₂ (fun i hi => by
          have := own (i+2) (by omega)
          have e₁ : o + 2 + i = o + (i + 2) := by omega
          have e₂ : 2 * (j+1) + i = 2 * j + (i + 2) := by omega
          rw [e₁, e₂, this])
      exact ⟨r, acc₄, h, t, fun s => s₄ (s₂ (s₁ s))⟩

/-! ## Shifts -/

/-- Bit k of a shifted word. `fill` enters from the left on a right shift. -/
def moved (left : Bool) (w : Nat) (x : Nat → Bool) (fill : Bool) (amount k : Nat) : Bool :=
  if left then (if k < amount then false else x (k - amount))
  else if amount + k < w then x (amount + k) else fill

theorem moved_moved (left : Bool) (w : Nat) (x : Nat → Bool) (fill : Bool) (a b k : Nat) :
    moved left w (moved left w x fill a) fill b k = moved left w x fill (a + b) k := by
  unfold moved
  cases left
  · simp only [Bool.false_eq_true, ite_false]
    by_cases h : b + k < w
    · by_cases g : a + (b + k) < w
      · have : a + b + k < w := by omega
        simp only [h, g, this, ite_true]; congr 1; omega
      · have : ¬ a + b + k < w := by omega
        simp only [h, g, this, ite_true, ite_false]
    · have : ¬ a + b + k < w := by omega
      simp only [h, this, ite_false]
  · simp only [ite_true]
    by_cases h : k < b
    · have : k < a + b := by omega
      simp only [h, this, ite_true]
    · by_cases g : k - b < a
      · have : k < a + b := by omega
        simp only [h, g, this, ite_true, ite_false]
      · have : ¬ k < a + b := by omega
        simp only [h, g, this, ite_false]; congr 1; omega

theorem mod_two_pow_succ (a n : Nat) : a % 2 ^ (n+1) = a % 2 ^ n + 2 ^ n * (a.testBit n).toNat := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ n) with h | h <;> simp [h]

/-- One multiplexer level for each bit of the count. A level whose bit is
false adds nothing. -/
noncomputable def shift (left : Bool) (w fill : Nat) (count : Bits) : Bits → Nat → Nat → List Clause → Word → Bool :=
  @List.rec Nat (fun _ => Bits → Nat → Nat → List Clause → Word → Bool) (fun now _ _ acc k => k now acc)
    (fun s _ ih now pow o acc k => test (Nat.beq s 64)
      (force (Nat.add o w) fun o => ih now (Nat.mul pow 2) o acc k)
      (zip (fun o a b => gMux s o b a) fill now
        (@Bool.rec (fun _ => Bits) (drop now pow) (zeros pow now) left) o acc fun now acc => force (Nat.add o w) fun o => ih now (Nat.mul pow 2) o acc k)) count

def stageMean (left : Bool) (w : Nat) (x : Nat → Bool) (count : Nat) (fill : Bool) (i : Nat) : Bool :=
  moved left w x fill (count % 2 ^ (i / w + 1)) (i % w)

theorem moved_pads {v : Valuation} (zero : v 32 = false) {left : Bool} {w fill pow : Nat} {now : Bits}
    {x : Nat → Bool} {f : Bool} (len : now.length = w) (hn : Lits v now x) (hf : Is v fill f) :
    Pads v fill (@Bool.rec (fun _ => Bits) (drop now pow) (zeros pow now) left) now.length (moved left w x f pow) := by
  intro i hi
  have p := hn.pads fill
  cases left
  · change Is v ((drop now pow).getD i fill) _
    rw [drop_eq, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    simp only [moved, Bool.false_eq_true, ite_false]
    split
    · exact p _ (by omega)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; exact hf
  · change Is v ((zeros pow now).getD i fill) _
    rw [zeros_getD]
    simp only [moved, ite_true]
    split
    · exact is_false zero
    · exact p _ (by omega)

theorem shift_sound {v : Valuation} (zero : v 32 = false) {left : Bool} {w fill count : Nat} {x : Nat → Bool}
    {f : Bool} (hf : Is v fill f) (c now : Bits) (n o : Nat) (acc : List Clause) (k : Word)
    (h : shift left w fill c now (2 ^ n) o acc k = true) (big : 32 ≤ o) (len : now.length = w)
    (hc : Lits v c (fun i => count.testBit (n+i))) (hn : Lits v now (moved left w x f (count % 2 ^ n)))
    (own : ∀ i, i < c.length * w → v (o + i) = stageMean left w x count f (n*w + i)) :
    ∃ r acc', k r acc' = true ∧ r.length = w ∧ Lits v r (moved left w x f (count % 2 ^ (n + c.length))) ∧
      (Sat v acc → Sat v acc') := by
  induction c generalizing now n o acc with
  | nil => exact ⟨now, acc, h, len, hn, id⟩
  | cons s c ih =>
    change test (Nat.beq s 64) (force (Nat.add o w) fun o => shift left w fill c now (Nat.mul (2 ^ n) 2) o acc k)
      (zip (fun o a b => gMux s o b a) fill now
        (@Bool.rec (fun _ => Bits) (drop now (2 ^ n)) (zeros (2 ^ n) now) left) o acc fun now acc => force (Nat.add o w) fun o => shift left w fill c now (Nat.mul (2 ^ n) 2) o acc k) = true at h
    have pow : Nat.mul (2 ^ n) 2 = 2 ^ (n+1) := (Nat.pow_succ ..).symm
    have grow : (s :: c).length * w = w + c.length * w := by rw [List.length_cons, Nat.add_mul]; omega
    have size : n + (s :: c).length = n + 1 + c.length := by rw [List.length_cons]; omega
    have bit : Is v s (count.testBit n) := hc.1
    have tail : Lits v c (fun i => count.testBit (n+1+i)) := hc.2.congr fun i _ => by
      change count.testBit _ = count.testBit _; congr 1; omega
    have own' : ∀ i, i < c.length * w → v (o + w + i) = stageMean left w x count f ((n+1)*w + i) := by
      intro i hi
      have := own (w + i) (by omega)
      have e₁ : o + w + i = o + (w + i) := by omega
      have e₂ : (n+1)*w + i = n*w + (w + i) := by rw [Nat.add_mul]; omega
      rw [e₁, e₂, this]
    have step : ∀ i, moved left w x f (count % 2 ^ (n+1)) i =
        if count.testBit n then moved left w (moved left w x f (count % 2 ^ n)) f (2 ^ n) i
        else moved left w x f (count % 2 ^ n) i := by
      intro i
      rw [mod_two_pow_succ]
      cases count.testBit n
      · simp
      · simp [moved_moved]
    rw [test_eq] at h
    split at h
    · next e =>
      rw [beq_iff] at e; subst e
      have off : count.testBit n = false := by rw [← bit.2]; exact (is_false zero).2
      replace h := force_true h
      rw [pow] at h
      rw [size]
      exact ih now (n+1) (o+w) acc h (by omega) len tail (hn.congr fun i _ => by rw [step i, off]; simp) own'
    · have pads := moved_pads (left := left) (pow := 2 ^ n) zero len hn hf
      obtain ⟨r, acc₁, h, l, hr, s₁⟩ := zip_sound (m := fun a b => if count.testBit n then b else a)
        (fun o a b acc k x y h big ha hb ho => gMux_sound zero h big bit hb ha ho) _ _ _ _ _ h big hn pads (by
          intro i hi
          rw [← step i, own i (by omega), stageMean]
          have p : (n*w + i)/w = n := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have q : (n*w + i)%w = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [p, q])
      replace h := force_true h
      rw [pow] at h
      rw [size]
      obtain ⟨r', acc₂, h, l', hr', s₂⟩ := ih r (n+1) (o+w) acc₁ h (by omega) (l.trans len) tail
        (hr.congr fun i _ => (step i).symm) own'
      exact ⟨r', acc₂, h, l', hr', fun s => s₂ (s₁ s)⟩

/-! ## A window of a shifted word

A read of a memory shifts the whole memory to the right and takes one word. Only the bits that
this word can come from matter. So the largest step of the shift goes first, and each step
halves what is left. -/

/-- The first `need` bits of a word after a shift to the right by the count. -/
noncomputable def look (w : Nat) (a : Bits) (count : Bits) : Nat → Nat → Nat → List Clause → Word → Bool :=
  @List.rec Nat (fun _ => Nat → Nat → Nat → List Clause → Word → Bool) (fun _ need _ acc k => k (take 64 need a) acc)
    (fun s _ ih step need o acc k => force (Nat.add o w) fun next =>
      test (Nat.beq s 64) (ih (Nat.mul step 2) need next acc k)
        (force (Nat.add need step) fun sum => force (@Bool.rec (fun _ => Nat) w sum (Nat.ble sum w)) fun more =>
          ih (Nat.mul step 2) more next acc fun r acc =>
            zip (fun o a b => gMux s o b a) 64 (take 64 need r) (drop r step) o acc k)) count

def lookMean (w : Nat) (x : Nat → Bool) (count i : Nat) : Bool := x (i % w + count / 2 ^ (i / w) * 2 ^ (i / w))

theorem div_two_pow (a n : Nat) : a / 2 ^ n * 2 ^ n = a / 2 ^ (n+1) * 2 ^ (n+1) + (a.testBit n).toNat * 2 ^ n := by
  have e : a / 2 ^ (n+1) = a / 2 ^ n / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have b : (a.testBit n).toNat = a / 2 ^ n % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ n) with h | h <;> simp [h]
  rw [e, b, Nat.pow_succ]
  generalize a / 2 ^ n = q
  have h : q = q / 2 * 2 + q % 2 := by omega
  calc q * 2 ^ n = (q / 2 * 2 + q % 2) * 2 ^ n := by rw [← h]
    _ = q / 2 * (2 ^ n * 2) + q % 2 * 2 ^ n := by rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 2 (2 ^ n)]

theorem look_sound {v : Valuation} (zero : v 32 = false) {w count : Nat} {x : Nat → Bool} (out : ∀ i, w ≤ i → x i = false)
    {a : Bits} (la : a.length = w) (ha : Lits v a x) (c : Bits) (n need o : Nat) (acc : List Clause) (k : Word)
    (h : look w a c (2 ^ n) need o acc k = true) (big : 32 ≤ o) (small : need ≤ w)
    (hc : Lits v c (fun i => count.testBit (n+i))) (top : count < 2 ^ (n + c.length))
    (own : ∀ i, i < c.length * w → v (o + i) = lookMean w x count (n*w + i)) :
    ∃ r acc', k r acc' = true ∧ r.length = need ∧ Lits v r (fun i => x (i + count / 2 ^ n * 2 ^ n)) ∧
      (Sat v acc → Sat v acc') := by
  induction c generalizing n need o acc k with
  | nil =>
    obtain ⟨l, t⟩ := take_spec 64 need a
    refine ⟨_, acc, h, l, Pads.lits (d := 64) fun i hi => ?_, id⟩
    rw [l] at hi
    rw [t i hi, Nat.div_eq_of_lt (by simpa using top), Nat.zero_mul, Nat.add_zero]
    exact ha.pads 64 i (by omega)
  | cons s c ih =>
    change force (Nat.add o w) (fun next => test (Nat.beq s 64) (look w a c (Nat.mul (2 ^ n) 2) need next acc k)
      (force (Nat.add need (2 ^ n)) fun sum => force (@Bool.rec (fun _ => Nat) w sum (Nat.ble sum w)) fun more =>
        look w a c (Nat.mul (2 ^ n) 2) more next acc fun r acc =>
          zip (fun o a b => gMux s o b a) 64 (take 64 need r) (drop r (2 ^ n)) o acc k)) = true at h
    have pow : Nat.mul (2 ^ n) 2 = 2 ^ (n+1) := (Nat.pow_succ ..).symm
    have grow : (s :: c).length * w = w + c.length * w := by rw [List.length_cons, Nat.add_mul]; omega
    have bit : Is v s (count.testBit n) := hc.1
    have tail : Lits v c (fun i => count.testBit (n+1+i)) := hc.2.congr fun i _ => by
      change count.testBit _ = count.testBit _; congr 1; omega
    have top' : count < 2 ^ (n + 1 + c.length) := by
      have : n + (s :: c).length = n + 1 + c.length := by rw [List.length_cons]; omega
      rwa [this] at top
    have own' : ∀ i, i < c.length * w → v (o + w + i) = lookMean w x count ((n+1)*w + i) := by
      intro i hi
      have := own (w + i) (by omega)
      have e₁ : o + w + i = o + (w + i) := by omega
      have e₂ : (n+1)*w + i = n*w + (w + i) := by rw [Nat.add_mul]; omega
      rw [e₁, e₂, this]
    rw [force_eq, test_eq] at h
    split at h
    · next e =>
      rw [beq_iff] at e; subst e
      have off : count.testBit n = false := by rw [← bit.2]; exact (is_false zero).2
      rw [pow] at h
      obtain ⟨r, acc', h, l, t, s⟩ := ih (n+1) need (o+w) acc k h (by omega) small tail top' own'
      refine ⟨r, acc', h, l, t.congr fun i _ => ?_, s⟩
      change x _ = x _
      rw [div_two_pow count n, off]; simp
    · simp only [force_eq] at h
      rw [pow] at h
      generalize em : @Bool.rec (fun _ => Nat) w (Nat.add need (2 ^ n)) (Nat.ble (Nat.add need (2 ^ n)) w) = more at h
      have cases_ : (more = need + 2 ^ n ∧ need + 2 ^ n ≤ w) ∨ (more = w ∧ w < need + 2 ^ n) := by
        cases g : Nat.ble (Nat.add need (2 ^ n)) w with
        | true => rw [g] at em; exact .inl ⟨em.symm, (ble_iff _ _).mp g⟩
        | false =>
          rw [g] at em
          refine .inr ⟨em.symm, Nat.lt_of_not_le fun le => ?_⟩
          have := (ble_iff (Nat.add need (2 ^ n)) w).mpr le
          rw [this] at g; cases g
      obtain ⟨r, acc₁, h, l, t, s₁⟩ := ih (n+1) more (o+w) acc _ h (by omega) (by omega) tail top' own'
      obtain ⟨lt, tt⟩ := take_spec 64 need r
      have first : Lits v (take 64 need r) (fun i => x (i + count / 2 ^ (n+1) * 2 ^ (n+1))) :=
        Pads.lits (d := 64) fun i hi => by
          rw [lt] at hi
          rw [tt i hi]
          exact t.pads 64 i (by omega)
      have second : Pads v 64 (drop r (2 ^ n)) (take 64 need r).length
          (fun i => x (i + 2 ^ n + count / 2 ^ (n+1) * 2 ^ (n+1))) := by
        intro i hi
        rw [lt] at hi
        rw [drop_eq, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
        by_cases g : 2 ^ n + i < r.length
        · have := t.pads 64 _ g
          dsimp only at this ⊢
          rw [Nat.add_comm i (2 ^ n)]; exact this
        · have none_ : x (i + 2 ^ n + count / 2 ^ (n+1) * 2 ^ (n+1)) = false := out _ (by
            have : w ≤ i + 2 ^ n := by omega
            exact Nat.le_trans this (Nat.le_add_right _ _))
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt g)]
          exact ⟨(is_false zero).1, (is_false zero).2.trans none_.symm⟩
      obtain ⟨r', acc₂, h, l', t', s₂⟩ := zip_sound (m := fun a b => if count.testBit n then b else a)
        (fun o a b acc k x y h big ha hb ho => gMux_sound zero h big bit hb ha ho) _ _ _ _ _ h big first second (by
          intro i hi
          rw [lt] at hi
          have p : (n*w + i)/w = n := by
            rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have q : (n*w + i)%w = i := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          rw [own i (by omega), lookMean, p, q, div_two_pow count n]
          cases count.testBit n
          · simp
          · simp only [Bool.toNat_true, Nat.one_mul, ite_true]; congr 1; omega)
      refine ⟨r', acc₂, h, l'.trans lt, t'.congr fun i _ => ?_, fun s => s₂ (s₁ s)⟩
      rw [div_two_pow count n]
      cases count.testBit n
      · simp
      · simp only [Bool.toNat_true, Nat.one_mul, ite_true]; congr 1; omega

/-! ## Products -/

/-- Product with the first n bits of y. -/
def partial_ (x y : BitVec w) : Nat → BitVec w
  | 0 => 0
  | n+1 => partial_ x y n + if y.getLsbD n then x <<< n else 0

theorem partial_full (x y : BitVec w) : partial_ x y w = x * y := by
  have key : ∀ n, partial_ x y (n+1) = BitVec.mulRec x y n := by
    intro n
    induction n with
    | zero => rw [partial_, partial_, BitVec.mulRec_zero_eq]; simp
    | succ n ih => rw [partial_, ih, BitVec.mulRec_succ_eq]
  cases w with
  | zero => exact BitVec.eq_of_getLsbD_eq fun i h => by omega
  | succ w => rw [key, BitVec.mulRec_eq_mul_signExtend_setWidth, BitVec.setWidth_setWidth_of_le _ (Nat.le_refl _)]; simp

/-- Add a shifted copy of the first operand for each bit of the second. Each step has w
variables for the copy and 3*w for the sum. -/
noncomputable def mul (w : Nat) (b : Bits) : Bits → Bits → Nat → List Clause → Word → Bool :=
  @List.rec Nat (fun _ => Bits → Bits → Nat → List Clause → Word → Bool) (fun _ sum _ acc k => k sum acc)
    (fun s _ ih now sum o acc k => force (Nat.add o (Nat.mul 4 w)) fun next =>
      test (Nat.beq s 64) (ih (take 64 w (64 :: now)) sum next acc k)
        (zip (fun o a _ => gAnd o a s) 64 now [] o acc fun row acc =>
          add sum row 64 (Nat.add o w) acc fun sum acc => ih (take 64 w (64 :: now)) sum next acc k)) b

def mulMean (x y : BitVec w) (i : Nat) : Bool :=
  let n := i / (4*w)
  let j := i % (4*w)
  if j < w then (x <<< n).getLsbD j && y.getLsbD n
  else sumMean (partial_ x y n) (if y.getLsbD n then x <<< n else 0) false (j - w)

theorem mul_sound {v : Valuation} (zero : v 32 = false) {x y : BitVec w} (b now sum : Bits) (n o : Nat)
    (acc : List Clause) (k : Word) (h : mul w b now sum o acc k = true) (big : 32 ≤ o) (len : n + b.length = w)
    (hb : Lits v b (fun i => y.getLsbD (n+i))) (hn : Rep v (x <<< n) now) (hs : Rep v (partial_ x y n) sum)
    (own : ∀ i, i < b.length * (4*w) → v (o + i) = mulMean x y (n*(4*w) + i)) :
    ∃ r acc', k r acc' = true ∧ Rep v (partial_ x y w) r ∧ (Sat v acc → Sat v acc') := by
  induction b generalizing now sum n o acc with
  | nil => simp only [List.length_nil, Nat.add_zero] at len; subst len; exact ⟨sum, acc, h, hs, id⟩
  | cons s b ih =>
    have e : mul w (s :: b) now sum o acc k = force (Nat.add o (Nat.mul 4 w)) fun next =>
      test (Nat.beq s 64) (mul w b (take 64 w (64 :: now)) sum next acc k)
        (zip (fun o a _ => gAnd o a s) 64 now [] o acc fun row acc =>
          add sum row 64 (Nat.add o w) acc fun sum acc => mul w b (take 64 w (64 :: now)) sum next acc k) := rfl
    rw [e, force_eq, test_eq] at h
    rw [List.length_cons] at len
    have grow : (s :: b).length * (4*w) = 4*w + b.length * (4*w) := by rw [List.length_cons, Nat.add_mul]; omega
    have next : Nat.add o (Nat.mul 4 w) = o + 4*w := rfl
    rw [next] at h
    have small : 0 < 4*w := by omega
    have spot : ∀ j, j < 4*w → v (o + j) = (if j < w then (x <<< n).getLsbD j && y.getLsbD n
        else sumMean (partial_ x y n) (if y.getLsbD n then x <<< n else 0) false (j - w)) := by
      intro j hj
      rw [own j (by omega), mulMean]
      have p : (n*(4*w) + j)/(4*w) = n := by
        rw [Nat.mul_comm, Nat.mul_add_div small, Nat.div_eq_of_lt hj, Nat.add_zero]
      have q : (n*(4*w) + j)%(4*w) = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      simp only [p, q]
    have bit : Is v s (y.getLsbD n) := hb.1
    have tail : Lits v b (fun i => y.getLsbD (n+1+i)) := hb.2.congr fun i _ => by
      change y.getLsbD _ = y.getLsbD _; congr 1; omega
    have own' : ∀ i, i < b.length * (4*w) → v (o + 4*w + i) = mulMean x y ((n+1)*(4*w) + i) := by
      intro i hi
      have := own (4*w + i) (by omega)
      have e₁ : o + 4*w + i = o + (4*w + i) := by omega
      have e₂ : (n+1)*(4*w) + i = n*(4*w) + (4*w + i) := by rw [Nat.add_mul]; omega
      rw [e₁, e₂, this]
    have moved : Rep v (x <<< (n+1)) (take 64 w (64 :: now)) := by
      obtain ⟨l, t⟩ := take_spec 64 w (64 :: now)
      refine ⟨l, Pads.lits (d := 64) fun i hi => ?_⟩
      rw [l] at hi
      rw [t i hi]
      cases i with
      | zero =>
        have : (x <<< (n+1)).getLsbD 0 = false := by rw [BitVec.getLsbD_shiftLeft]; simp
        rw [this]; exact is_false zero
      | succ i =>
        have : (x <<< (n+1)).getLsbD (i+1) = (x <<< n).getLsbD i := by
          rw [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_shiftLeft]
          have a : decide (i+1 < w) = true := decide_eq_true hi
          have b : decide (i < w) = true := decide_eq_true (by omega)
          have c : decide (i+1 < n+1) = decide (i < n) := by simp
          rw [a, b, c, Nat.add_sub_add_right]
        rw [this]
        have := hn.2.pads 64 i (by rw [hn.1]; omega)
        simpa using this
    split at h
    · next e =>
      rw [beq_iff] at e; subst e
      have off : y.getLsbD n = false := by rw [← bit.2]; exact (is_false zero).2
      exact ih _ _ (n+1) (o+4*w) acc h (by omega) (by omega) tail moved
        (by rw [partial_, off]; simpa using hs) own'
    · obtain ⟨row, acc₁, h, l, hr, s₁⟩ := zip_sound (m := fun a _ => a && y.getLsbD n)
        (fun o a b acc k p q h big ha _ ho => gAnd_sound zero h big ha bit ho) now [] o acc _ h big hn.2
        (y := fun _ => false) (fun i _ => by simpa using is_false zero) (fun i hi => by
          rw [hn.1] at hi; rw [spot i (by omega), ite_eq_left hi])
      have hrow : Rep v (if y.getLsbD n then x <<< n else 0) row :=
        ⟨l.trans hn.1, hr.congr fun i _ => by cases y.getLsbD n <;> simp⟩
      have at0 : ∀ {f : Nat → Bool}, (fun i => f (0+i)) = f := by intro f; funext i; rw [Nat.zero_add]
      obtain ⟨r, acc₂, h, l₂, t, s₂⟩ := add_sound (x := partial_ x y n) (y := if y.getLsbD n then x <<< n else 0)
        (c := false) zero sum row 0 64 (Nat.add o w) acc₁ _ h (Nat.le_trans big (Nat.le_add_right _ _)) (by rw [hs.1]; omega)
        (by rw [at0]; exact hs.2) (by rw [at0]; exact hrow.2) (by rw [BitVec.carry_zero]; exact is_false zero)
        (fun i hi => by
          rw [hs.1] at hi
          have e : Nat.add o w + i = o + (w + i) := Nat.add_assoc ..
          rw [e, spot (w+i) (by omega), ite_eq_right (by omega), Nat.mul_zero, Nat.zero_add]
          congr 1; omega)
      have hsum : Rep v (partial_ x y (n+1)) r := ⟨l₂.trans hs.1, t.congr fun i hi => by
        rw [l₂, hs.1] at hi
        rw [partial_, BitVec.getLsbD_add hi, ← Bool.xor_assoc, Nat.zero_add]⟩
      obtain ⟨r', acc₃, h, hr', s₃⟩ := ih _ _ (n+1) (o+4*w) acc₂ h (by omega) (by omega) tail moved hsum own'
      exact ⟨r', acc₃, h, hr', fun s => s₃ (s₂ (s₁ s))⟩

/-- Every literal is a constant. -/
noncomputable def fixed (a : Bits) : Bool := @List.rec Nat (fun _ => Bool) true (fun x _ ih => test (Nat.ble x 65) ih false) a

/-! ## Operations -/

/-- Variables of an operation, after those of its operands. -/
noncomputable def ownBin (op : Binary) (w : Nat) : Nat :=
  @Binary.rec (fun _ => Nat) w w w (Nat.mul 3 w) (Nat.mul 3 w) (Nat.add (Nat.mul w (Nat.mul 4 w)) w) (Nat.mul w w) (Nat.mul w w) (Nat.mul w w) w w w w op

noncomputable def ownCmp (op : Cmp) (w : Nat) : Nat :=
  @Cmp.rec (fun _ => Nat) (Nat.mul 2 w) (Nat.add w 2) (Nat.add w 2) (Nat.add w 2) (Nat.add w 2) op

noncomputable def bin (op : Binary) (w : Nat) (a b : Bits) (o : Nat) (acc : List Clause) (k : Word) : Bool :=
  @Binary.rec (fun _ => Bool)
    (zip gAnd 64 a b o acc k) (zip gOr 64 a b o acc k) (zip gXor 64 a b o acc k)
    (add a b 64 o acc k) (add a (mapFlip b) 65 o acc k)
    (test (test (fixed b) true (Nat.ble w 10)) (mul w b a (constant w 0) o acc k)
      (k (fresh w (Nat.add o (Nat.mul w (Nat.mul 4 w)))) acc))
    (shift true w 64 b a 1 o acc k) (shift false w 64 b a 1 o acc k) (shift false w (last a) b a 1 o acc k)
    (k (fresh w o) acc) (k (fresh w o) acc) (k (fresh w o) acc) (k (fresh w o) acc) op

theorem test_true (t e : Bool) : test true t e = t := rfl

/-- `a < b` when no carry leaves `a + ~b + 1`. A signed order also compares the signs. -/
noncomputable def less (signed : Bool) (w : Nat) (a b : Bits) (o : Nat) (acc : List Clause) (k : Kont) : Bool :=
  carry a (mapFlip b) 65 o acc fun c acc =>
    test signed
      (gXor (Nat.add o w) (last a) (last b) acc fun s acc => gXor (Nat.add (Nat.add o w) 1) s (Nat.xor c 1) acc k)
      (k (Nat.xor c 1) acc)

noncomputable def cmp (op : Cmp) (w : Nat) (a b : Bits) (o : Nat) (acc : List Clause) (k : Word) : Bool :=
  @Cmp.rec (fun _ => Bool)
    (same a b 65 o acc fun l acc => k [l] acc)
    (less false w a b o acc fun l acc => k [l] acc) (less false w b a o acc fun l acc => k [Nat.xor l 1] acc)
    (less true w a b o acc fun l acc => k [l] acc) (less true w b a o acc fun l acc => k [Nat.xor l 1] acc) op

def meanBin (op : Binary) (x y : BitVec w) (i : Nat) : Bool :=
  match op with
  | .and => x.getLsbD i && y.getLsbD i
  | .or => x.getLsbD i || y.getLsbD i
  | .xor => x.getLsbD i ^^ y.getLsbD i
  | .add => sumMean x y false i
  | .sub => sumMean x (~~~y) true i
  | .mul => if i < w*(4*w) then mulMean x y i else (x * y).getLsbD (i - w*(4*w))
  | .shl => stageMean true w x.getLsbD y.toNat false i
  | .lshr => stageMean false w x.getLsbD y.toNat false i
  | .ashr => stageMean false w x.getLsbD y.toNat x.msb i
  | op => (op.apply x y).getLsbD i

def meanLess (x y : BitVec w) (i : Nat) : Bool :=
  if i < w then BitVec.carry (i+1) x (~~~y) true
  else if i = w then x.msb ^^ y.msb
  else (x.msb ^^ y.msb) ^^ x.ult y

def meanCmp (op : Cmp) (x y : BitVec w) (i : Nat) : Bool :=
  match op with
  | .eq => sameMean x y i
  | .ult | .slt => meanLess x y i
  | .ule | .sle => meanLess y x i

theorem Rep.pads {v : Valuation} {x : BitVec w} {l : Bits} (h : Rep v x l) (d : Nat) :
    Pads v d l w x.getLsbD := by
  have := h.2.pads d; rwa [h.1] at this

theorem mapFlip_rep {v : Valuation} {x : BitVec w} {l : Bits} (h : Rep v x l) : Rep v (~~~x) (mapFlip l) :=
  ⟨by rw [mapFlip_length, h.1], (mapFlip_lits h.2).congr fun i hi => by
    rw [mapFlip_length, h.1] at hi; simp [hi]⟩

theorem last_rep {v : Valuation} (zero : v 32 = false) {x : BitVec w} {l : Bits} (h : Rep v x l) : Is v (last l) x.msb := by
  have := last_lits zero h.2
  rw [h.1] at this
  rw [BitVec.msb_eq_getLsbD_last]
  split at this
  · next e => subst e; simpa using this
  · exact this

/-- The continuation got literals for the word, with true clauses. -/
def Gives (v : Valuation) (acc : List Clause) (k : Word) (x : BitVec w) : Prop :=
  ∃ r acc', k r acc' = true ∧ Rep v x r ∧ (Sat v acc → Sat v acc')

theorem bin_sound {v : Valuation} (zero : v 32 = false) (op : Binary) {x y : BitVec w} {a b : Bits} {o : Nat}
    {acc : List Clause} {k : Word} (h : bin op w a b o acc k = true) (big : 32 ≤ o) (ha : Rep v x a) (hb : Rep v y b)
    (own : ∀ i, i < ownBin op w → v (o + i) = meanBin op x y i) : Gives v acc k (op.apply x y) := by
  have la := ha.1
  have pb : Pads v 64 b a.length y.getLsbD := fun i hi => hb.pads 64 i (by omega)
  have at0 : ∀ {f : Nat → Bool}, (fun i => f (0+i)) = f := by intro f; funext i; rw [Nat.zero_add]
  have count : Lits v b (fun i => y.toNat.testBit (0+i)) := by rw [at0]; exact hb.2
  have base : ∀ (left : Bool) (f : Bool), Lits v a (moved left w x.getLsbD f (y.toNat % 2 ^ 0)) := by
    intro left f
    refine ha.2.congr fun i hi => ?_
    rw [Nat.pow_zero, Nat.mod_one, moved]
    cases left
    · have : i < w := by omega
      simp only [Bool.false_eq_true, ite_false, Nat.zero_add, this, ite_true]
    · simp
  have full : y.toNat % 2 ^ (0 + b.length) = y.toNat := by rw [Nat.zero_add, hb.1]; exact Nat.mod_eq_of_lt y.isLt
  have zmul : ∀ i, 0 * w + i = i := by intro i; omega
  have free : k (fresh w o) acc = true → (∀ i, i < w → v (o+i) = (op.apply x y).getLsbD i) → Gives v acc k (op.apply x y) := by
    intro h own
    obtain ⟨l, f⟩ := fresh_lits (v := v) w o big
    exact ⟨_, _, h, ⟨l, f.congr fun i hi => own i (by omega)⟩, id⟩
  cases op
  case and =>
    obtain ⟨r, acc', h, l, t, s⟩ := zip_sound (fun _ _ _ _ _ _ _ => gAnd_sound zero) _ _ _ _ _ h big ha.2 pb
      (fun i hi => own i (by rw [la] at hi; exact hi))
    exact ⟨r, acc', h, ⟨l.trans la, t.congr fun i _ => by simp [Binary.apply]⟩, s⟩
  case or =>
    obtain ⟨r, acc', h, l, t, s⟩ := zip_sound (fun _ _ _ _ _ _ _ => gOr_sound zero) _ _ _ _ _ h big ha.2 pb
      (fun i hi => own i (by rw [la] at hi; exact hi))
    exact ⟨r, acc', h, ⟨l.trans la, t.congr fun i _ => by simp [Binary.apply]⟩, s⟩
  case xor =>
    obtain ⟨r, acc', h, l, t, s⟩ := zip_sound (fun _ _ _ _ _ _ _ => gXor_sound zero) _ _ _ _ _ h big ha.2 pb
      (fun i hi => own i (by rw [la] at hi; exact hi))
    exact ⟨r, acc', h, ⟨l.trans la, t.congr fun i _ => by simp [Binary.apply]⟩, s⟩
  case add =>
    obtain ⟨r, acc', h, l, t, s⟩ := add_sound (x := x) (y := y) (c := false) zero a b 0 64 o acc k h big (by omega)
      (by rw [at0]; exact ha.2) (by rw [at0]; exact hb.2) (by rw [BitVec.carry_zero]; exact is_false zero)
      (fun i hi => by rw [Nat.mul_zero, Nat.zero_add]; exact own i (by rw [la] at hi; exact hi))
    refine ⟨r, acc', h, ⟨l.trans la, t.congr fun i hi => ?_⟩, s⟩
    rw [Binary.apply, BitVec.getLsbD_add (by omega), ← Bool.xor_assoc, Nat.zero_add]
  case sub =>
    have nb := mapFlip_rep hb
    obtain ⟨r, acc', h, l, t, s⟩ := add_sound (x := x) (y := ~~~y) (c := true) zero a (mapFlip b) 0 65 o acc k h big (by omega)
      (by rw [at0]; exact ha.2) (by rw [at0]; exact nb.2) (by rw [BitVec.carry_zero]; exact is_true zero)
      (fun i hi => by rw [Nat.mul_zero, Nat.zero_add]; exact own i (by rw [la] at hi; exact hi))
    refine ⟨r, acc', h, ⟨l.trans la, t.congr fun i hi => ?_⟩, s⟩
    have e : x - y = x + ~~~y + BitVec.setWidth w (BitVec.ofBool true) := by
      rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp
    rw [Binary.apply, e, BitVec.getLsbD_add_add_bool (by omega), ← Bool.xor_assoc, Nat.zero_add]
  case shl =>
    obtain ⟨r, acc', h, l, t, s⟩ := shift_sound (left := true) (count := y.toNat) (x := x.getLsbD) zero (is_false zero)
      b a 0 o acc k h big la count (base _ _)
      (fun i hi => by rw [zmul]; exact own i (by rw [hb.1] at hi; exact hi))
    refine ⟨r, acc', h, ⟨l, t.congr fun i hi => ?_⟩, s⟩
    rw [full, Binary.apply, BitVec.getLsbD_shiftLeft]
    have : i < w := by omega
    by_cases h : i < y.toNat <;> simp [moved, h, this]
  case lshr =>
    obtain ⟨r, acc', h, l, t, s⟩ := shift_sound (left := false) (count := y.toNat) (x := x.getLsbD) zero (is_false zero)
      b a 0 o acc k h big la count (base _ _)
      (fun i hi => by rw [zmul]; exact own i (by rw [hb.1] at hi; exact hi))
    refine ⟨r, acc', h, ⟨l, t.congr fun i hi => ?_⟩, s⟩
    rw [full, Binary.apply, BitVec.getLsbD_ushiftRight]
    by_cases h : y.toNat + i < w
    · simp [moved, h]
    · simp only [moved, h, Bool.false_eq_true, ite_false]; exact (BitVec.getLsbD_of_ge _ _ (by omega)).symm
  case ashr =>
    obtain ⟨r, acc', h, l, t, s⟩ := shift_sound (left := false) (count := y.toNat) (x := x.getLsbD) zero (last_rep zero ha)
      b a 0 o acc k h big la count (base _ _)
      (fun i hi => by rw [zmul]; exact own i (by rw [hb.1] at hi; exact hi))
    refine ⟨r, acc', h, ⟨l, t.congr fun i hi => ?_⟩, s⟩
    rw [full, Binary.apply, BitVec.getLsbD_sshiftRight]
    have : ¬ w ≤ i := by omega
    simp [moved, this]
  case mul =>
    change test _ (mul w b a (constant w 0) o acc k) (k (fresh w (o + w*(4*w))) acc) = true at h
    have own : ∀ i, i < w*(4*w) + w → v (o+i) = if i < w*(4*w) then mulMean x y i else (x * y).getLsbD (i - w*(4*w)) := own
    rw [test_eq] at h
    split at h
    · have start : Rep v (x <<< 0) a := ⟨la, ha.2.congr fun i _ => by simp⟩
      have none_ : Rep v (partial_ x y 0) (constant w 0) := by
        obtain ⟨l, t⟩ := constant_lits (v := v) zero w 0
        exact ⟨l, t.congr fun i _ => by simp [partial_]⟩
      obtain ⟨r, acc', h, hr, s⟩ := mul_sound zero b a (constant w 0) 0 o acc k h big (by rw [Nat.zero_add]; exact hb.1)
        (by rw [at0]; exact hb.2) start none_ (fun i hi => by
          rw [hb.1] at hi
          have : i < w*(4*w) := hi
          rw [own i (by omega), ite_eq_left this, Nat.zero_mul, Nat.zero_add])
      rw [partial_full] at hr
      exact ⟨r, acc', h, hr, s⟩
    · obtain ⟨l, f⟩ := fresh_lits (v := v) w (o + w*(4*w)) (by omega)
      refine ⟨_, _, h, ⟨l, f.congr fun i hi => ?_⟩, id⟩
      rw [Nat.add_assoc, own _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left]; rfl
  all_goals exact free h own

theorem less_sound {v : Valuation} (zero : v 32 = false) (signed : Bool) {x y : BitVec w} {a b : Bits} {o : Nat}
    {acc : List Clause} {k : Kont} (h : less signed w a b o acc k = true) (big : 32 ≤ o) (ha : Rep v x a) (hb : Rep v y b)
    (own : ∀ i, i < w + 2 → v (o + i) = meanLess x y i) :
    Yields v acc k (if signed then (x.msb ^^ y.msb) ^^ x.ult y else x.ult y) := by
  have at0 : ∀ {f : Nat → Bool}, (fun i => f (0+i)) = f := by intro f; funext i; rw [Nat.zero_add]
  have nb := mapFlip_rep hb
  have la := ha.1
  obtain ⟨c, acc₁, h, hc, s₁⟩ := carry_sound (x := x) (y := ~~~y) (c := true) a (mapFlip b) 0 65 o acc _ h big (by omega)
    (by rw [at0]; exact ha.2) (by rw [at0]; exact nb.2) (by rw [BitVec.carry_zero]; exact is_true zero)
    (fun i hi => by rw [own i (by omega), meanLess, ite_eq_left (by omega), Nat.zero_add])
  have under : Is v (Nat.xor c 1) (x.ult y) := by rw [BitVec.ult_eq_not_carry]; exact hc.flip
  cases signed
  · exact ⟨_, _, h, under, s₁⟩
  · dsimp only at h
    rw [test_true] at h
    obtain ⟨l₂, acc₂, h, i₂, s₂⟩ := gXor_sound zero h (Nat.le_trans big (Nat.le_add_right _ _)) (last_rep zero ha) (last_rep zero hb)
      (by change v (o+w) = _; rw [own w (by omega), meanLess, ite_eq_right (by omega), ite_eq_left rfl])
    obtain ⟨l₃, acc₃, h, i₃, s₃⟩ := gXor_sound zero h (by change 32 ≤ o+w+1; omega) i₂ under
      (by change v (o+w+1) = _; rw [Nat.add_assoc, own _ (by omega), meanLess, ite_eq_right (by omega), ite_eq_right (by omega)])
    exact ⟨l₃, acc₃, h, i₃, fun s => s₃ (s₂ (s₁ s))⟩

theorem cmp_sound {v : Valuation} (zero : v 32 = false) (op : Cmp) {x y : BitVec w} {a b : Bits} {o : Nat}
    {acc : List Clause} {k : Word} (h : cmp op w a b o acc k = true) (big : 32 ≤ o) (ha : Rep v x a) (hb : Rep v y b)
    (own : ∀ i, i < ownCmp op w → v (o + i) = meanCmp op x y i) : Gives v acc k (op.apply x y) := by
  have at0 : ∀ {f : Nat → Bool}, (fun i => f (0+i)) = f := by intro f; funext i; rw [Nat.zero_add]
  have lift : ∀ {l : Nat} {b : Bool}, Is v l b → Rep v (BitVec.ofBool b) [l] := by
    intro l b h; exact ⟨rfl, by simpa using h, trivial⟩
  have la := ha.1
  cases op
  case eq =>
    obtain ⟨l, acc', h, i, s⟩ := same_sound (x := x) (y := y) zero a b 0 65 o acc _ h big (by omega)
      (by rw [at0]; exact ha.2) (by rw [at0]; exact hb.2)
      (by have : alike x y 0 = true := by simp [alike]
          rw [this]; exact is_true zero)
      (fun i hi => by rw [Nat.mul_zero, Nat.zero_add]; exact own i (by rw [la] at hi; exact hi))
    have e : (x == y) = alike x y w := by
      rw [alike, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h _ _ => by rw [h], fun h => BitVec.eq_of_getLsbD_eq fun k hk => h k hk⟩
    exact ⟨_, _, h, by rw [Cmp.apply, e]; exact lift i, s⟩
  case ult =>
    obtain ⟨l, acc', h, i, s⟩ := less_sound zero false h big ha hb own
    exact ⟨_, _, h, lift i, s⟩
  case ule =>
    obtain ⟨l, acc', h, i, s⟩ := less_sound zero false h big hb ha own
    exact ⟨_, _, h, by rw [Cmp.apply, BitVec.ule_eq_not_ult]; exact lift i.flip, s⟩
  case slt =>
    obtain ⟨l, acc', h, i, s⟩ := less_sound zero true h big ha hb own
    exact ⟨_, _, h, by rw [Cmp.apply, BitVec.slt_eq_ult]; exact lift i, s⟩
  case sle =>
    obtain ⟨l, acc', h, i, s⟩ := less_sound zero true h big hb ha own
    exact ⟨_, _, h, by rw [Cmp.apply, BitVec.sle_eq_not_slt, BitVec.slt_eq_ult]; exact lift i.flip, s⟩

/-! ## Expressions

Each expression comes with a number of bits that its surroundings read. Only a shift to the
right makes use of it. -/

/-- The operation is a shift to the right of which fewer than all bits are read. -/
noncomputable def windowed (n : Nat) (op : Binary) (w : Nat) : Bool :=
  @Binary.rec (fun _ => Bool) false false false false false false false (Nat.ble (Nat.succ n) w) false false false false false op

theorem windowed_iff {n : Nat} {op : Binary} {w : Nat} : windowed n op w = true ↔ op = .lshr ∧ n < w := by
  cases op
  case lshr => exact ⟨fun h => ⟨rfl, (ble_iff _ _).mp h⟩, fun h => (ble_iff _ _).mpr h.2⟩
  all_goals exact ⟨fun h => (by cases h), fun h => (by cases h.1)⟩

noncomputable def binN (n : Nat) (op : Binary) (w : Nat) (a b : Bits) (o : Nat) (acc : List Clause) (k : Word) : Bool :=
  test (windowed n op w) (look w a b 1 n o acc k) (bin op w a b o acc k)

noncomputable def meanN (n : Nat) (op : Binary) (x y : BitVec w) (i : Nat) : Bool :=
  if windowed n op w = true then lookMean w x.getLsbD y.toNat i else meanBin op x y i

/-- Literals for the first n bits of a word, or for all of it. -/
def Near (v : Valuation) (n : Nat) (x : BitVec w) (l : Bits) : Prop :=
  (w ≤ n → Rep v x l) ∧ (∀ i, i < n → i < w → Is v (l.getD i 64) (x.getLsbD i)) ∧ l.length ≤ w

theorem Rep.near {v : Valuation} {x : BitVec w} {l : Bits} (h : Rep v x l) (n : Nat) : Near v n x l :=
  ⟨fun _ => h, fun i _ hi => h.pads 64 i hi, Nat.le_of_eq h.1⟩

theorem binN_sound {v : Valuation} (zero : v 32 = false) (n : Nat) (op : Binary) {x y : BitVec w} {a b : Bits} {o : Nat}
    {acc : List Clause} {k : Word} (h : binN n op w a b o acc k = true) (big : 32 ≤ o) (ha : Rep v x a) (hb : Rep v y b)
    (own : ∀ i, i < ownBin op w → v (o + i) = meanN n op x y i) :
    ∃ r acc', k r acc' = true ∧ Near v n (op.apply x y) r ∧ (Sat v acc → Sat v acc') := by
  rw [binN, test_eq] at h
  split at h
  · next e =>
    obtain ⟨eq, small⟩ := windowed_iff.mp e
    subst eq
    have at0 : ∀ {f : Nat → Bool}, (fun i => f (0+i)) = f := by intro f; funext i; rw [Nat.zero_add]
    obtain ⟨r, acc', h, l, t, s⟩ := look_sound (count := y.toNat) (x := x.getLsbD) zero (fun i hi => BitVec.getLsbD_of_ge _ _ hi)
      ha.1 ha.2 b 0 n o acc k h big (Nat.le_of_lt small) (by rw [at0]; exact hb.2)
      (by rw [Nat.zero_add, hb.1]; exact y.isLt)
      (fun i hi => by
        rw [hb.1] at hi
        rw [own i hi, meanN, ite_eq_left e, Nat.zero_mul, Nat.zero_add])
    refine ⟨r, acc', h, ⟨fun le => absurd le (by omega), fun i hi hw => ?_, by omega⟩, s⟩
    have := t.pads 64 i (by omega)
    dsimp only at this
    rw [Nat.pow_zero, Nat.div_one, Nat.mul_one] at this
    rw [Binary.apply, BitVec.getLsbD_ushiftRight, Nat.add_comm]
    exact this
  · next e =>
    obtain ⟨r, acc', h, t, s⟩ := bin_sound zero op h big ha hb (fun i hi => by rw [own i hi, meanN, ite_eq_right e])
    exact ⟨r, acc', h, t.near n, s⟩

/-- Number of variables of an expression. -/
noncomputable def size : Expr w → Nat
  | .input _ | .lit _ => 0
  | .inv x | .slice _ x | .zext x | .sext x => size x
  | .bin op x y => size x + (size y + ownBin op w)
  | .mux s x y => size s + (size x + (size y + w))
  | .cat x y => size x + size y
  | @Expr.cmp n op x y => size x + (size y + ownCmp op n)

/-- Meaning of the variables of an expression of which n bits are read. -/
noncomputable def mean (env : Env) : {w : Nat} → Nat → Expr w → Nat → Bool
  | _, _, .input _, _ | _, _, .lit _, _ => false
  | w, _, .inv x, i => mean env w x i
  | w, _, .slice lo x, i => mean env (lo + w) x i
  | _, _, @Expr.zext m _ x, i | _, _, @Expr.sext m _ x, i => mean env m x i
  | w, n, .bin op x y, i =>
    if i < size x then mean env w x i
    else if i - size x < size y then mean env w y (i - size x)
    else meanN n op (x.eval env) (y.eval env) (i - size x - size y)
  | w, _, .mux s x y, i =>
    if i < size s then mean env 1 s i
    else if i - size s < size x then mean env w x (i - size s)
    else if i - size s - size x < size y then mean env w y (i - size s - size x)
    else (if s.eval env = 1 then x.eval env else y.eval env).getLsbD (i - size s - size x - size y)
  | _, _, @Expr.cat m n x y, i => if i < size x then mean env m x i else mean env n y (i - size x)
  | _, _, @Expr.cmp m op x y, i =>
    if i < size x then mean env m x i
    else if i - size x < size y then mean env m y (i - size x)
    else meanCmp op (x.eval env) (y.eval env) (i - size x - size y)

abbrev Lookup := Nat → Option (Nat × Bits)
/-- Receives the literals, the next variable and the clauses. -/
abbrev Result := Bits → Nat → List Clause → Bool

/-- Use the literals of a wire. Fails if it has none of this width. -/
noncomputable def fetch (e : Option (Nat × Bits)) (w : Nat) (k : Bits → Bool) : Bool :=
  @Option.rec (Nat × Bits) (fun _ => Bool) false
    (fun p => @Prod.rec Nat Bits (fun _ => Bool) (fun m l => test (Nat.beq m w) (k l) false) p) e

theorem fetch_eq {e : Option (Nat × Bits)} {w : Nat} {k : Bits → Bool} (h : fetch e w k = true) :
    ∃ l, e = some (w, l) ∧ k l = true := by
  cases e with
  | none => cases h
  | some p =>
    obtain ⟨m, l⟩ := p
    change test (Nat.beq m w) (k l) false = true at h
    rw [test_eq] at h
    split at h
    · next e => rw [beq_iff] at e; subst e; exact ⟨l, rfl, h⟩
    · cases h

/-- Pass on the clauses of an expression whose variables start at o, and the literals of its first n bits. -/
noncomputable def blastN (get : Lookup) {w : Nat} (e : Expr w) : Nat → Nat → List Clause → Result → Bool :=
  @Expr.rec (fun _ _ => Nat → Nat → List Clause → Result → Bool)
    (fun {w} i _ o acc k => fetch (get i) w fun l => k l o acc)
    (fun {w} x _ o acc k => force x.toNat fun n => k (constant w n) o acc)
    (fun {w} _ hx _ o acc k => hx w o acc fun a o acc => k (mapFlip a) o acc)
    (fun {w} op _ _ hx hy n o acc k => hx w o acc fun a o acc => hy w o acc fun b o acc =>
      binN n op w a b o acc fun r acc => force (Nat.add o (ownBin op w)) fun o => k r o acc)
    (fun {w} _ _ _ hs hx hy _ o acc k => hs 1 o acc fun s o acc => hx w o acc fun a o acc => hy w o acc fun b o acc =>
      zip (gMux (last s)) 64 a b o acc fun r acc => force (Nat.add o w) fun o => k r o acc)
    (fun {m n} _ _ hx hy _ o acc k => hx m o acc fun a o acc => hy n o acc fun b o acc => k (append b a) o acc)
    (fun {_ w} lo _ hx _ o acc k => hx (Nat.add lo w) o acc fun a o acc => k (take 64 w (drop a lo)) o acc)
    (fun {w} op _ _ hx hy _ o acc k => hx w o acc fun a o acc => hy w o acc fun b o acc =>
      cmp op w a b o acc fun r acc => force (Nat.add o (ownCmp op w)) fun o => k r o acc)
    (fun {m w} _ hx _ o acc k => hx m o acc fun a o acc => k (take 64 w a) o acc)
    (fun {m w} _ hx _ o acc k => hx m o acc fun a o acc => k (take (last a) w a) o acc) w e

/-- The same for all bits. -/
noncomputable def blast (get : Lookup) {w : Nat} (e : Expr w) : Nat → List Clause → Result → Bool := blastN get e w

theorem blastN_input (get : Lookup) (w i n o : Nat) (acc : List Clause) (k : Result) :
    blastN get (.input i : Expr w) n o acc k = fetch (get i) w fun l => k l o acc := rfl

theorem blastN_lit (get : Lookup) (x : BitVec w) (n o : Nat) (acc : List Clause) (k : Result) :
    blastN get (.lit x) n o acc k = force x.toNat fun n => k (constant w n) o acc := rfl

/-- Every table entry gives the literals of its wire. -/
def Fits (v : Valuation) (get : Lookup) (env : Env) : Prop :=
  ∀ i w l, get i = some (w, l) → Rep v (env w i) l

theorem take_rep {v : Valuation} {w m d : Nat} {x : BitVec m} {y : BitVec w} {a : Bits} (h : Rep v x a)
    (low : ∀ i, i < w → i < m → x.getLsbD i = y.getLsbD i) (high : ∀ i, i < w → m ≤ i → Is v d (y.getLsbD i)) :
    Rep v y (take d w a) := by
  obtain ⟨l, t⟩ := take_spec d w a
  refine ⟨l, Pads.lits (d := d) fun i hi => ?_⟩
  rw [l] at hi
  rw [t i hi]
  by_cases b : i < m
  · rw [← low i hi b]; exact h.pads d i b
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [h.1]; omega)]; exact high i hi (by omega)

theorem blastN_sound {v : Valuation} (zero : v 32 = false) {get : Lookup} {env : Env} (fits : Fits v get env)
    {w : Nat} (e : Expr w) (n o : Nat) (acc : List Clause) (k : Result) (h : blastN get e n o acc k = true) (big : 32 ≤ o)
    (own : ∀ i, i < size e → v (o + i) = mean env n e i) :
    ∃ r acc', k r (o + size e) acc' = true ∧ Near v n (e.eval env) r ∧ (Sat v acc → Sat v acc') := by
  induction e generalizing n o acc k with
  | input i =>
    rw [blastN_input] at h
    obtain ⟨l, e, h⟩ := fetch_eq h
    exact ⟨l, acc, h, (fits _ _ _ e).near n, id⟩
  | lit x =>
    rw [blastN_lit, force_eq] at h
    exact ⟨_, acc, h, Rep.near (constant_lits zero _ _) n, id⟩
  | inv x ih =>
    obtain ⟨a, acc₁, h, ha, s₁⟩ := ih _ _ _ _ h big own
    exact ⟨_, _, h, (mapFlip_rep (ha.1 (Nat.le_refl _))).near n, s₁⟩
  | bin op x y hx hy =>
    simp only [size] at own ⊢
    obtain ⟨a, acc₁, h, ha, s₁⟩ := hx _ _ _ _ h big (fun i hi => by rw [own i (by omega), mean, ite_eq_left hi])
    obtain ⟨b, acc₂, h, hb, s₂⟩ := hy _ _ _ _ h (by omega) (fun i hi => by
      rw [Nat.add_assoc, own _ (by omega), mean, ite_eq_right (by omega)]
      have : size x + i - size x = i := by omega
      rw [this, ite_eq_left hi])
    replace ha := ha.1 (Nat.le_refl _)
    replace hb := hb.1 (Nat.le_refl _)
    obtain ⟨r, acc₃, h, hr, s₃⟩ := binN_sound zero n op h (by omega) ha hb (fun i hi => by
      have e : o + size x + size y + i = o + (size x + size y + i) := by omega
      rw [e, own _ (by omega), mean, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; omega)
    replace h := force_true h
    exact ⟨r, acc₃, by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact h, hr, fun s => s₃ (s₂ (s₁ s))⟩
  | mux s x y hs hx hy =>
    simp only [size] at own ⊢
    obtain ⟨c, acc₀, h, hc, s₀⟩ := hs _ _ _ _ h big (fun i hi => by rw [own i (by omega), mean, ite_eq_left hi])
    obtain ⟨a, acc₁, h, ha, s₁⟩ := hx _ _ _ _ h (by omega) (fun i hi => by
      rw [Nat.add_assoc, own _ (by omega), mean, ite_eq_right (by omega)]
      have : size s + i - size s = i := by omega
      rw [this, ite_eq_left hi])
    obtain ⟨b, acc₂, h, hb, s₂⟩ := hy _ _ _ _ h (by omega) (fun i hi => by
      have e : o + size s + size x + i = o + (size s + size x + i) := by omega
      rw [e, own _ (by omega), mean, ite_eq_right (by omega), ite_eq_right (by omega)]
      have : size s + size x + i - size s - size x = i := by omega
      rw [this, ite_eq_left hi])
    replace hc := hc.1 (Nat.le_refl _)
    replace ha := ha.1 (Nat.le_refl _)
    replace hb := hb.1 (Nat.le_refl _)
    have sel : (s.eval env).msb = decide (s.eval env = 1) := by
      generalize s.eval env = b; revert b; decide
    have eq : ∀ i, ((Expr.mux s x y).eval env).getLsbD i =
        if (s.eval env).msb then (x.eval env).getLsbD i else (y.eval env).getLsbD i := by
      intro i; rw [sel]; simp only [Expr.eval]
      by_cases g : s.eval env = 1
      · simp only [g, decide_true, ite_true]
      · simp only [g, decide_false, ite_false, Bool.false_eq_true]
    have pb : Pads v 64 b a.length (y.eval env).getLsbD := fun i hi => hb.pads 64 i (by rw [← ha.1]; exact hi)
    obtain ⟨r, acc₃, h, l, hr, s₃⟩ := zip_sound (m := fun a b => if (s.eval env).msb then a else b)
      (fun o a b acc k x y h big ha hb ho => gMux_sound zero h big (last_rep zero hc) ha hb ho) _ _ _ _ _ h (by omega) ha.2 pb
      (fun i hi => by
        rw [ha.1] at hi
        have g : o + size s + size x + size y + i = o + (size s + size x + size y + i) := by omega
        rw [g, own _ (by omega), mean, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ← eq]
        simp only [Expr.eval]
        congr 1; omega)
    replace h := force_true h
    exact ⟨r, acc₃, by rw [← Nat.add_assoc, ← Nat.add_assoc, ← Nat.add_assoc]; exact h,
      Rep.near ⟨l.trans ha.1, hr.congr fun i _ => (eq i).symm⟩ n, fun s => s₃ (s₂ (s₁ (s₀ s)))⟩
  | @cat m q x y hx hy =>
    simp only [size] at own ⊢
    obtain ⟨a, acc₁, h, ha, s₁⟩ := hx _ _ _ _ h big (fun i hi => by rw [own i (by omega), mean, ite_eq_left hi])
    obtain ⟨b, acc₂, h, hb, s₂⟩ := hy _ _ _ _ h (by omega) (fun i hi => by
      rw [Nat.add_assoc, own _ (by omega), mean, ite_eq_right (by omega)]
      congr 1; omega)
    replace ha := ha.1 (Nat.le_refl _)
    replace hb := hb.1 (Nat.le_refl _)
    refine ⟨_, _, by rw [← Nat.add_assoc]; exact h, Rep.near ⟨?_, append_lits (hb.2.congr fun i hi => ?_) (ha.2.congr fun i hi => ?_)⟩ n,
      fun s => s₂ (s₁ s)⟩
    · rw [append_eq, List.length_append, ha.1, hb.1, Nat.add_comm]
    · rw [hb.1] at hi; simp [Expr.eval, BitVec.getLsbD_append, hi]
    · rw [hb.1]; simp [Expr.eval, BitVec.getLsbD_append]
  | @slice m w lo x ih =>
    obtain ⟨a, acc₁, h, ha, s₁⟩ := ih _ _ _ _ h big own
    refine ⟨_, _, h, Rep.near ?_ n, s₁⟩
    obtain ⟨l, t⟩ := take_spec 64 w (drop a lo)
    refine ⟨l, Pads.lits (d := 64) fun i hi => ?_⟩
    rw [l] at hi
    rw [t i hi, drop_eq, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]
    have e : ((x.eval env).extractLsb' lo w).getLsbD i = (x.eval env).getLsbD (lo + i) := by
      rw [BitVec.getLsbD_extractLsb']; simp [hi]
    simp only [Expr.eval, e]
    by_cases b : lo + i < m
    · exact ha.2.1 _ (Nat.add_lt_add_left hi lo) b
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := ha.2.2; omega), BitVec.getLsbD_of_ge _ _ (by omega)]
      exact is_false zero
  | @cmp q op x y hx hy =>
    simp only [size] at own ⊢
    obtain ⟨a, acc₁, h, ha, s₁⟩ := hx _ _ _ _ h big (fun i hi => by rw [own i (by omega), mean, ite_eq_left hi])
    obtain ⟨b, acc₂, h, hb, s₂⟩ := hy _ _ _ _ h (by omega) (fun i hi => by
      rw [Nat.add_assoc, own _ (by omega), mean, ite_eq_right (by omega)]
      have : size x + i - size x = i := by omega
      rw [this, ite_eq_left hi])
    replace ha := ha.1 (Nat.le_refl _)
    replace hb := hb.1 (Nat.le_refl _)
    obtain ⟨r, acc₃, h, hr, s₃⟩ := cmp_sound zero op h (by omega) ha hb (fun i hi => by
      have e : o + size x + size y + i = o + (size x + size y + i) := by omega
      rw [e, own _ (by omega), mean, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; omega)
    replace h := force_true h
    exact ⟨r, acc₃, by rw [← Nat.add_assoc, ← Nat.add_assoc]; exact h, hr.near n, fun s => s₃ (s₂ (s₁ s))⟩
  | @zext m w x ih =>
    obtain ⟨a, acc₁, h, ha, s₁⟩ := ih _ _ _ _ h big own
    replace ha := ha.1 (Nat.le_refl _)
    refine ⟨_, _, h, Rep.near (take_rep ha (fun i hi _ => ?_) (fun i hi g => ?_)) n, s₁⟩
    · simp [Expr.eval, hi]
    · have : ((Expr.zext x : Expr w).eval env).getLsbD i = false := by
        simp only [Expr.eval, BitVec.getLsbD_setWidth]; rw [BitVec.getLsbD_of_ge _ _ g]; simp
      rw [this]; exact is_false zero
  | @sext m w x ih =>
    obtain ⟨a, acc₁, h, ha, s₁⟩ := ih _ _ _ _ h big own
    replace ha := ha.1 (Nat.le_refl _)
    refine ⟨_, _, h, Rep.near (take_rep ha (fun i hi g => ?_) (fun i hi g => ?_)) n, s₁⟩
    · rw [Expr.eval, BitVec.getLsbD_signExtend, ite_eq_left g, decide_eq_true hi, Bool.true_and]
    · have : ((Expr.sext x : Expr w).eval env).getLsbD i = (x.eval env).msb := by
        rw [Expr.eval, BitVec.getLsbD_signExtend, ite_eq_right (by omega), decide_eq_true hi, Bool.true_and]
      rw [this]; exact last_rep zero ha

theorem blast_sound {v : Valuation} (zero : v 32 = false) {get : Lookup} {env : Env} (fits : Fits v get env)
    {w : Nat} (e : Expr w) (o : Nat) (acc : List Clause) (k : Result) (h : blast get e o acc k = true) (big : 32 ≤ o)
    (own : ∀ i, i < size e → v (o + i) = mean env w e i) :
    ∃ r acc', k r (o + size e) acc' = true ∧ Rep v (e.eval env) r ∧ (Sat v acc → Sat v acc') := by
  obtain ⟨r, acc', h, t, s⟩ := blastN_sound zero fits e w o acc k h big own
  exact ⟨r, acc', h, t.1 (Nat.le_refl _), s⟩

end Verilog2Lean.Blast
