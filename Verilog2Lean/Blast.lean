import Verilog2Lean.Refute
import Verilog2Lean.Netlist

/-!
Clauses for circuit expressions.

`blast e base` names the internal bits of e with the variables from `base` on
and returns one literal for each result bit, with the clauses that define the
variables. `mean` says which value each variable has in a real evaluation.
`blast_sound` shows that these values satisfy all clauses and that the
literals equal the result. Division, remainder and multiplication get free
result variables, so nothing is claimed about them.
-/
namespace Verilog2Lean.Blast
open Circuit Refute

abbrev Cnf := List (List Nat)
abbrev Bits := List Nat

def Sat (v : Valuation) (cs : Cnf) : Prop := ∀ c ∈ cs, ∃ l ∈ c, lit v l = true

theorem Sat.nil {v : Valuation} : Sat v [] := by intro c h; cases h
theorem Sat.append {v : Valuation} {a b : Cnf} (ha : Sat v a) (hb : Sat v b) : Sat v (a ++ b) := by
  intro c h
  rcases List.mem_append.mp h with h | h
  · exact ha c h
  · exact hb c h

/-- A literal with the clauses that define it. -/
def Good (v : Valuation) (g : Nat × Cnf) (b : Bool) : Prop := lit v g.1 = b ∧ Sat v g.2

theorem lit_two_mul (v : Valuation) (o : Nat) : lit v (2*o) = v o := by
  have a : 2*o/2 = o := by omega
  have b : 2*o%2 = 0 := by omega
  simp [lit, a, b]
theorem lit_two_mul_add_one (v : Valuation) (o : Nat) : lit v (2*o+1) = !(v o) := by
  have a : (2*o+1)/2 = o := by omega
  have b : (2*o+1)%2 = 1 := by omega
  simp [lit, a, b]

section Gates
variable {v : Valuation} (zero : v 0 = false)

def mkAnd (o a b : Nat) : Nat × Cnf :=
  if a = 0 then (0, []) else if b = 0 then (0, []) else
  if a = 1 then (b, []) else if b = 1 then (a, []) else
  if a = b then (a, []) else
  (2*o, [[2*o+1, a], [2*o+1, b], [2*o, flip a, flip b]])

def mkXor (o a b : Nat) : Nat × Cnf :=
  if a = 0 then (b, []) else if b = 0 then (a, []) else
  if a = 1 then (flip b, []) else if b = 1 then (flip a, []) else
  if a = b then (0, []) else
  (2*o, [[2*o+1, a, b], [2*o+1, flip a, flip b], [2*o, flip a, b], [2*o, a, flip b]])

def negate (g : Nat × Cnf) : Nat × Cnf := (flip g.1, g.2)
def mkOr (o a b : Nat) : Nat × Cnf := negate (mkAnd o (flip a) (flip b))

/-- `s ? a : b` -/
def mkMux (o s a b : Nat) : Nat × Cnf :=
  if s = 1 then (a, []) else if s = 0 then (b, []) else
  if a = b then (a, []) else
  (2*o, [[2*o, flip s, flip a], [2*o+1, flip s, a], [2*o, s, flip b], [2*o+1, s, b],
         [2*o, flip a, flip b], [2*o+1, a, b]])

def mkMaj (o a b c : Nat) : Nat × Cnf :=
  if a = b then (a, []) else if a = c then (a, []) else if b = c then (b, []) else
  (2*o, [[2*o, flip a, flip b], [2*o, flip a, flip c], [2*o, flip b, flip c],
         [2*o+1, a, b], [2*o+1, a, c], [2*o+1, b, c]])

include zero

theorem lit_zero : lit v 0 = false := by simp [lit, zero]
theorem lit_one : lit v 1 = true := by simp [lit, zero]

theorem mkAnd_good {o a b : Nat} {x y : Bool} (ha : lit v a = x) (hb : lit v b = y)
    (ho : v o = (x && y)) : Good v (mkAnd o a b) (x && y) := by
  have z := lit_zero zero
  have u := lit_one zero
  unfold mkAnd
  split
  · next h => subst h; rw [z] at ha; subst ha; exact ⟨z, .nil⟩
  split
  · next h => subst h; rw [z] at hb; subst hb; exact ⟨by simp [z], .nil⟩
  split
  · next h => subst h; rw [u] at ha; subst ha; exact ⟨by simpa using hb, .nil⟩
  split
  · next h => subst h; rw [u] at hb; subst hb; exact ⟨by simpa using ha, .nil⟩
  split
  · next h => subst h; rw [ha] at hb; subst hb; exact ⟨by simpa using ha, .nil⟩
  refine ⟨by rw [lit_two_mul, ho], ?_⟩
  simp only [Sat, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, lit_two_mul, lit_two_mul_add_one, lit_flip, ha, hb, ho]
  cases x <;> cases y <;> decide

theorem mkXor_good {o a b : Nat} {x y : Bool} (ha : lit v a = x) (hb : lit v b = y)
    (ho : v o = (x ^^ y)) : Good v (mkXor o a b) (x ^^ y) := by
  have z := lit_zero zero
  have u := lit_one zero
  unfold mkXor
  split
  · next h => subst h; rw [z] at ha; subst ha; exact ⟨by simpa using hb, .nil⟩
  split
  · next h => subst h; rw [z] at hb; subst hb; exact ⟨by simpa using ha, .nil⟩
  split
  · next h => subst h; rw [u] at ha; subst ha; exact ⟨by simp [lit_flip, hb], .nil⟩
  split
  · next h => subst h; rw [u] at hb; subst hb; exact ⟨by simp [lit_flip, ha], .nil⟩
  split
  · next h => subst h; rw [ha] at hb; subst hb; exact ⟨by simp [z], .nil⟩
  refine ⟨by rw [lit_two_mul, ho], ?_⟩
  simp only [Sat, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, lit_two_mul, lit_two_mul_add_one, lit_flip, ha, hb, ho]
  cases x <;> cases y <;> decide

omit zero in
theorem negate_good {g : Nat × Cnf} {b : Bool} (h : Good v g b) : Good v (negate g) (!b) :=
  ⟨by rw [negate, lit_flip, h.1], h.2⟩

theorem mkOr_good {o a b : Nat} {x y : Bool} (ha : lit v a = x) (hb : lit v b = y)
    (ho : v o = (!x && !y)) : Good v (mkOr o a b) (x || y) := by
  have h := negate_good (mkAnd_good zero (o := o) (by rw [lit_flip, ha]) (by rw [lit_flip, hb]) ho)
  simpa [mkOr] using h

theorem mkMux_good {o s a b : Nat} {c x y : Bool} (hs : lit v s = c) (ha : lit v a = x)
    (hb : lit v b = y) (ho : v o = if c then x else y) :
    Good v (mkMux o s a b) (if c then x else y) := by
  have z := lit_zero zero
  have u := lit_one zero
  unfold mkMux
  split
  · next h => subst h; rw [u] at hs; subst hs; exact ⟨by simpa using ha, .nil⟩
  split
  · next h => subst h; rw [z] at hs; subst hs; exact ⟨by simpa using hb, .nil⟩
  split
  · next h => subst h; rw [ha] at hb; subst hb; exact ⟨by simpa using ha, .nil⟩
  refine ⟨by rw [lit_two_mul, ho], ?_⟩
  simp only [Sat, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, lit_two_mul, lit_two_mul_add_one, lit_flip, hs, ha, hb, ho]
  cases c <;> cases x <;> cases y <;> decide

omit zero in
theorem mkMaj_good {o a b c : Nat} {x y w : Bool} (ha : lit v a = x) (hb : lit v b = y)
    (hc : lit v c = w) (ho : v o = Bool.atLeastTwo x y w) :
    Good v (mkMaj o a b c) (Bool.atLeastTwo x y w) := by
  unfold mkMaj
  split
  · next h => subst h; rw [ha] at hb; subst hb; exact ⟨by rw [ha]; cases x <;> cases w <;> rfl, .nil⟩
  split
  · next h => subst h; rw [ha] at hc; subst hc; exact ⟨by rw [ha]; cases x <;> cases y <;> rfl, .nil⟩
  split
  · next h => subst h; rw [hb] at hc; subst hc; exact ⟨by rw [hb]; cases x <;> cases y <;> rfl, .nil⟩
  refine ⟨by rw [lit_two_mul, ho], ?_⟩
  simp only [Sat, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    exists_eq_or_imp, exists_eq_left, lit_two_mul, lit_two_mul_add_one, lit_flip, ha, hb, hc, ho]
  cases x <;> cases y <;> cases w <;> decide

end Gates

/-! ## Words -/

def at_ (l : Bits) (k : Nat) : Nat := l.getD k 0

/-- The literals give the word, and are false above its width. -/
def Rep (v : Valuation) (x : BitVec w) (l : Bits) : Prop := ∀ k, lit v (at_ l k) = x.getLsbD k

def word (w : Nat) (f : Nat → Nat × Cnf) : Bits × Cnf :=
  ((List.range w).map fun k => (f k).1, (List.range w).flatMap fun k => (f k).2)

theorem word_sound {v : Valuation} (zero : v 0 = false) {x : BitVec w} {f : Nat → Nat × Cnf}
    (h : ∀ k, k < w → Good v (f k) (x.getLsbD k)) : Rep v x (word w f).1 ∧ Sat v (word w f).2 := by
  constructor
  · intro k
    unfold at_ word
    by_cases b : k < w
    · have : ((List.range w).map fun k => (f k).1).getD k 0 = (f k).1 := by
        simp [List.getD_eq_getElem?_getD, b]
      simp only [this]; exact (h k b).1
    · have : ((List.range w).map fun k => (f k).1).getD k 0 = 0 := by
        simp [List.getD_eq_getElem?_getD, b]
      simp only [this]
      rw [BitVec.getLsbD_of_ge _ _ (by omega)]; exact lit_zero zero
  · intro c hc
    simp only [word, List.mem_flatMap, List.mem_range] at hc
    obtain ⟨k, b, m⟩ := hc
    exact (h k b).2 c m

/-! ## Carries -/

def carryAt (o : Nat) (a b : Nat → Nat) (first : Nat) : Nat → Nat × Cnf
  | 0 => (first, [])
  | n+1 => mkMaj (o + 3*n + 2) (a n) (b n) (carryAt o a b first n).1

theorem carryAt_good {v : Valuation} {x y : BitVec w} {a b : Nat → Nat}
    {o first : Nat} {c : Bool} (start : lit v first = c) (n : Nat)
    (ha : ∀ k, k < n → lit v (a k) = x.getLsbD k) (hb : ∀ k, k < n → lit v (b k) = y.getLsbD k)
    (own : ∀ k, k < n → v (o + 3*k + 2) = BitVec.carry (k+1) x y c) :
    Good v (carryAt o a b first n) (BitVec.carry n x y c) := by
  induction n with
  | zero => rw [BitVec.carry_zero]; exact ⟨start, .nil⟩
  | succ n ih =>
    have p := ih (fun k h => ha k (by omega)) (fun k h => hb k (by omega)) (fun k h => own k (by omega))
    rw [BitVec.carry_succ]
    exact mkMaj_good (ha n (by omega)) (hb n (by omega)) p.1 (by rw [own n (by omega), BitVec.carry_succ])

/-- One bit of a sum. The clauses include those of the carry out of it. -/
def sumAt (o : Nat) (a b : Nat → Nat) (first k : Nat) : Nat × Cnf :=
  let half := mkXor (o + 3*k) (a k) (b k)
  let full := mkXor (o + 3*k + 1) half.1 (carryAt o a b first k).1
  (full.1, half.2 ++ full.2 ++ (carryAt o a b first (k+1)).2)

/-- Meaning of the variables of an adder. -/
def sumMean (x y : BitVec w) (c : Bool) (i : Nat) : Bool :=
  let k := i / 3
  if i % 3 = 0 then x.getLsbD k ^^ y.getLsbD k
  else if i % 3 = 1 then (x.getLsbD k ^^ y.getLsbD k) ^^ BitVec.carry k x y c
  else BitVec.carry (k+1) x y c

theorem sumAt_good {v : Valuation} (zero : v 0 = false) {x y : BitVec w} {a b : Nat → Nat}
    {o first : Nat} {c : Bool} (start : lit v first = c)
    (ha : ∀ k, k < w → lit v (a k) = x.getLsbD k) (hb : ∀ k, k < w → lit v (b k) = y.getLsbD k)
    (own : ∀ i, i < 3*w → v (o + i) = sumMean x y c i) (k : Nat) (hk : k < w) :
    Good v (sumAt o a b first k) ((x.getLsbD k ^^ y.getLsbD k) ^^ BitVec.carry k x y c) := by
  have m0 : v (o + 3*k) = (x.getLsbD k ^^ y.getLsbD k) := by
    rw [own _ (by omega)]
    have p : 3*k/3 = k := by omega
    have q : 3*k%3 = 0 := by omega
    simp [sumMean, p, q]
  have m1 : v (o + 3*k + 1) = ((x.getLsbD k ^^ y.getLsbD k) ^^ BitVec.carry k x y c) := by
    rw [Nat.add_assoc, own _ (by omega)]
    have p : (3*k+1)/3 = k := by omega
    have q : (3*k+1)%3 = 1 := by omega
    simp [sumMean, p, q]
  have m2 : ∀ j, j < w → v (o + 3*j + 2) = BitVec.carry (j+1) x y c := by
    intro j hj
    rw [Nat.add_assoc, own _ (by omega)]
    have p : (3*j+2)/3 = j := by omega
    have q : (3*j+2)%3 = 2 := by omega
    simp [sumMean, p, q]
  have half := mkXor_good zero (ha k hk) (hb k hk) m0
  have low := carryAt_good start k (fun j h => ha j (by omega)) (fun j h => hb j (by omega))
    (fun j h => m2 j (by omega))
  have high := carryAt_good start (k+1) (fun j h => ha j (by omega)) (fun j h => hb j (by omega))
    (fun j h => m2 j (by omega))
  have full := mkXor_good zero half.1 low.1 m1
  exact ⟨full.1, (half.2.append full.2).append high.2⟩

/-! ## Equality -/

def sameAt (o : Nat) (a b : Nat → Nat) : Nat → Nat × Cnf
  | 0 => (1, [])
  | n+1 =>
    let d := mkXor (o + 2*n) (a n) (b n)
    let r := mkAnd (o + 2*n + 1) (sameAt o a b n).1 (flip d.1)
    (r.1, d.2 ++ r.2)

def sameMean (x y : BitVec w) (i : Nat) : Bool :=
  if i % 2 = 0 then x.getLsbD (i/2) ^^ y.getLsbD (i/2)
  else decide (∀ k, k < i/2 + 1 → x.getLsbD k = y.getLsbD k)

theorem same_succ (x y : BitVec w) (n : Nat) :
    decide (∀ k, k < n+1 → x.getLsbD k = y.getLsbD k) =
      (decide (∀ k, k < n → x.getLsbD k = y.getLsbD k) && !(x.getLsbD n ^^ y.getLsbD n)) := by
  rw [Bool.eq_iff_iff]
  have same : ∀ p q : Bool, (p ^^ q) = false ↔ p = q := by decide
  simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', same]
  constructor
  · exact fun h => ⟨fun k hk => h k (by omega), h n (by omega)⟩
  · intro ⟨t, h⟩ k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with g | g
    · exact t k g
    · subst g; exact h

theorem sameAt_good {v : Valuation} (zero : v 0 = false) {x y : BitVec w} {a b : Nat → Nat} {o : Nat}
    (ha : ∀ k, lit v (a k) = x.getLsbD k) (hb : ∀ k, lit v (b k) = y.getLsbD k) (n : Nat)
    (own : ∀ i, i < 2*n → v (o + i) = sameMean x y i) :
    Good v (sameAt o a b n) (decide (∀ k, k < n → x.getLsbD k = y.getLsbD k)) := by
  induction n with
  | zero => exact ⟨by simp [sameAt, lit_one zero], .nil⟩
  | succ n ih =>
    have p := ih (fun i h => own i (by omega))
    have m0 : v (o + 2*n) = (x.getLsbD n ^^ y.getLsbD n) := by
      rw [own _ (by omega)]
      have p : 2*n/2 = n := by omega
      have q : 2*n%2 = 0 := by omega
      simp [sameMean, p, q]
    have m1 : v (o + 2*n + 1) = decide (∀ k, k < n+1 → x.getLsbD k = y.getLsbD k) := by
      rw [Nat.add_assoc, own _ (by omega)]
      have p : (2*n+1)/2 = n := by omega
      have q : (2*n+1)%2 = 1 := by omega
      simp [sameMean, p, q]
    have d := mkXor_good zero (ha n) (hb n) m0
    have r := mkAnd_good zero (o := o + 2*n + 1) p.1 (by rw [lit_flip, d.1]) (by rw [m1, same_succ])
    rw [same_succ]
    exact ⟨r.1, d.2.append r.2⟩

/-- Clauses of every step of the comparison. -/
def sameAll (o : Nat) (a b : Nat → Nat) (n : Nat) : Cnf :=
  (List.range n).flatMap fun k => (sameAt o a b (k+1)).2

theorem sameAll_sat {v : Valuation} (zero : v 0 = false) {x y : BitVec w} {a b : Nat → Nat} {o : Nat}
    (ha : ∀ k, lit v (a k) = x.getLsbD k) (hb : ∀ k, lit v (b k) = y.getLsbD k) (n : Nat)
    (own : ∀ i, i < 2*n → v (o + i) = sameMean x y i) : Sat v (sameAll o a b n) := by
  intro c hc
  simp only [sameAll, List.mem_flatMap, List.mem_range] at hc
  obtain ⟨k, h, m⟩ := hc
  exact (sameAt_good zero ha hb (k+1) (fun i hi => own i (by omega))).2 c m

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

/-- Literals after the first n bits of the count have acted. -/
def stage (o : Nat) (left : Bool) (w : Nat) (a c : Nat → Nat) (fill : Nat) : Nat → Nat → Nat × Cnf
  | 0, k => (a k, [])
  | n+1, k =>
    let from_ := if left then (if k < 2 ^ n then 0 else (stage o left w a c fill n (k - 2 ^ n)).1)
      else if 2 ^ n + k < w then (stage o left w a c fill n (2 ^ n + k)).1 else fill
    mkMux (o + n*w + k) (c n) from_ (stage o left w a c fill n k).1

theorem mod_two_pow_succ (a n : Nat) : a % 2 ^ (n+1) = a % 2 ^ n + 2 ^ n * (a.testBit n).toNat := by
  rw [Nat.pow_succ, Nat.mod_mul, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ n) with h | h <;> simp [h]

def stageMean (left : Bool) (w : Nat) (x : Nat → Bool) (count : Nat) (fill : Bool) (i : Nat) : Bool :=
  moved left w x fill (count % 2 ^ (i / w + 1)) (i % w)

theorem stage_good {v : Valuation} (zero : v 0 = false) {left : Bool} {w o fill count : Nat}
    {a c : Nat → Nat} {x : Nat → Bool} {f : Bool} (ha : ∀ k, k < w → lit v (a k) = x k)
    (hc : ∀ k, lit v (c k) = count.testBit k) (hf : lit v fill = f) (n : Nat)
    (own : ∀ i, i < n*w → v (o + i) = stageMean left w x count f i) (k : Nat) (hk : k < w) :
    Good v (stage o left w a c fill n k) (moved left w x f (count % 2 ^ n) k) := by
  induction n generalizing k with
  | zero =>
    refine ⟨?_, .nil⟩
    simp only [stage, Nat.pow_zero, Nat.mod_one]
    rw [ha k hk]; cases left <;> simp [moved, hk]
  | succ n ih =>
    have grow : n*w ≤ (n+1)*w := Nat.mul_le_mul_right _ (by omega)
    have low := ih (fun i h => own i (by omega))
    have here : v (o + n*w + k) = moved left w x f (count % 2 ^ (n+1)) k := by
      have e : (n+1)*w = n*w + w := by rw [Nat.add_mul, Nat.one_mul]
      rw [Nat.add_assoc, own _ (by omega)]
      have p : (n*w + k)/w = n := by
        rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
      have q : (n*w + k)%w = k := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
      simp only [stageMean, p, q]
    have step : moved left w x f (count % 2 ^ (n+1)) k =
        if count.testBit n then moved left w (moved left w x f (count % 2 ^ n)) f (2 ^ n) k
        else moved left w x f (count % 2 ^ n) k := by
      rw [mod_two_pow_succ]
      cases count.testBit n
      · simp
      · simp [moved_moved]
    have from_ : lit v (if left then (if k < 2 ^ n then 0 else (stage o left w a c fill n (k - 2 ^ n)).1)
        else if 2 ^ n + k < w then (stage o left w a c fill n (2 ^ n + k)).1 else fill) =
        moved left w (moved left w x f (count % 2 ^ n)) f (2 ^ n) k := by
      rw [moved]
      cases left
      · simp only [Bool.false_eq_true, ite_false]
        split
        · next h => exact (low _ h).1
        · exact hf
      · simp only [ite_true]
        split
        · exact lit_zero zero
        · exact (low _ (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hk)).1
    rw [step]
    exact mkMux_good zero (hc n) from_ (low k hk).1 (by rw [here, step])

def shiftAll (o : Nat) (left : Bool) (w : Nat) (a c : Nat → Nat) (fill : Nat) : Cnf :=
  (List.range w).flatMap fun n => (List.range w).flatMap fun k => (stage o left w a c fill (n+1) k).2

theorem shiftAll_sat {v : Valuation} (zero : v 0 = false) {left : Bool} {w o fill count : Nat}
    {a c : Nat → Nat} {x : Nat → Bool} {f : Bool} (ha : ∀ k, k < w → lit v (a k) = x k)
    (hc : ∀ k, lit v (c k) = count.testBit k) (hf : lit v fill = f)
    (own : ∀ i, i < w*w → v (o + i) = stageMean left w x count f i) :
    Sat v (shiftAll o left w a c fill) := by
  intro d hd
  simp only [shiftAll, List.mem_flatMap, List.mem_range] at hd
  obtain ⟨n, hn, k, hk, m⟩ := hd
  have : (n+1)*w ≤ w*w := Nat.mul_le_mul_right _ (by omega)
  exact (stage_good zero ha hc hf (n+1) (fun i h => own i (by omega)) k hk).2 d m

/-! ## Expressions -/

def constant (b : Bool) : Nat := if b then 1 else 0

theorem constant_lit {v : Valuation} (zero : v 0 = false) (b : Bool) : lit v (constant b) = b := by
  cases b
  · exact lit_zero zero
  · exact lit_one zero

/-- Number of variables that an operation adds after those of its operands. -/
def ownBin (op : Binary) (w : Nat) : Nat :=
  match op with
  | .and | .or | .xor => w
  | .add | .sub => 3*w
  | .shl | .lshr | .ashr => w*w
  | _ => w

def ownCmp (op : Cmp) (w : Nat) : Nat :=
  match op with
  | .eq => 2*w
  | _ => 3*w + 2

def size : Expr w → Nat
  | .input _ | .lit _ => 0
  | .inv x | .slice _ x | .zext x | .sext x => size x
  | .bin op x y => size x + (size y + ownBin op w)
  | .mux s x y => size s + (size x + (size y + w))
  | .cat x y => size x + size y
  | @Expr.cmp n op x y => size x + (size y + ownCmp op n)

def meanBin (op : Binary) (x y : BitVec w) (i : Nat) : Bool :=
  match op with
  | .and => x.getLsbD i && y.getLsbD i
  | .or => !(x.getLsbD i) && !(y.getLsbD i)
  | .xor => x.getLsbD i ^^ y.getLsbD i
  | .add => sumMean x y false i
  | .sub => sumMean x (~~~y) true i
  | .shl => stageMean true w x.getLsbD y.toNat false i
  | .lshr => stageMean false w x.getLsbD y.toNat false i
  | .ashr => stageMean false w x.getLsbD y.toNat x.msb i
  | op => (op.apply x y).getLsbD i

/-- `x < y` when no carry leaves `x + ~y + 1`. A signed order also compares the signs. -/
def meanLess (x y : BitVec w) (i : Nat) : Bool :=
  if i < 3*w then sumMean x (~~~y) true i
  else if i = 3*w then x.msb ^^ y.msb
  else (x.msb ^^ y.msb) ^^ x.ult y

def meanCmp (op : Cmp) (x y : BitVec w) (i : Nat) : Bool :=
  match op with
  | .eq => sameMean x y i
  | .ult | .slt => meanLess x y i
  | .ule | .sle => meanLess y x i

def mean (env : Env) : Expr w → Nat → Bool
  | .input _, _ | .lit _, _ => false
  | .inv x, i | .slice _ x, i | .zext x, i | .sext x, i => mean env x i
  | .bin op x y, i =>
    if i < size x then mean env x i
    else if i - size x < size y then mean env y (i - size x)
    else meanBin op (x.eval env) (y.eval env) (i - size x - size y)
  | .mux s x y, i =>
    if i < size s then mean env s i
    else if i - size s < size x then mean env x (i - size s)
    else if i - size s - size x < size y then mean env y (i - size s - size x)
    else (if s.eval env = 1 then x.eval env else y.eval env).getLsbD (i - size s - size x - size y)
  | .cat x y, i => if i < size x then mean env x i else mean env y (i - size x)
  | .cmp op x y, i =>
    if i < size x then mean env x i
    else if i - size x < size y then mean env y (i - size x)
    else meanCmp op (x.eval env) (y.eval env) (i - size x - size y)

abbrev Lookup := Nat → Option (Nat × Bits)

def bin (op : Binary) (w o : Nat) (a b : Nat → Nat) : Bits × Cnf :=
  match op with
  | .and => word w fun k => mkAnd (o+k) (a k) (b k)
  | .or => word w fun k => mkOr (o+k) (a k) (b k)
  | .xor => word w fun k => mkXor (o+k) (a k) (b k)
  | .add => word w fun k => sumAt o a b 0 k
  | .sub => word w fun k => sumAt o a (fun k => flip (b k)) 1 k
  | .shl => ((word w (stage o true w a b 0 w)).1, shiftAll o true w a b 0)
  | .lshr => ((word w (stage o false w a b 0 w)).1, shiftAll o false w a b 0)
  | .ashr => ((word w (stage o false w a b (a (w-1)) w)).1, shiftAll o false w a b (a (w-1)))
  | _ => word w fun k => (2*(o+k), [])

/-- The literal and clauses of an unsigned or signed `a < b`. -/
def less (signed : Bool) (w o : Nat) (a b : Nat → Nat) : Nat × Cnf :=
  let chain := (word w (sumAt o a (fun k => flip (b k)) 1)).2
  let under := flip (carryAt o a (fun k => flip (b k)) 1 w).1
  if signed then
    let signs := mkXor (o + 3*w) (a (w-1)) (b (w-1))
    let r := mkXor (o + 3*w + 1) signs.1 under
    (r.1, chain ++ signs.2 ++ r.2)
  else (under, chain)

def cmp (op : Cmp) (w o : Nat) (a b : Nat → Nat) : Nat × Cnf :=
  match op with
  | .eq => ((sameAt o a b w).1, sameAll o a b w)
  | .ult => less false w o a b
  | .slt => less true w o a b
  | .ule => negate (less false w o b a)
  | .sle => negate (less true w o b a)

/-- Every wire that the expression reads has literals of the right width. -/
def ready (get : Lookup) : Expr w → Bool
  | .input i => match get i with
    | some (m, _) => decide (m = w)
    | none => false
  | .lit _ => true
  | .inv x | .slice _ x | .zext x | .sext x => ready get x
  | .bin _ x y | .cmp _ x y | .cat x y => ready get x && ready get y
  | .mux s x y => ready get s && ready get x && ready get y

/-- Literals and clauses, with internal variables from the given number on.
An unknown wire yields no literals, and `ready` then fails. -/
def blast (get : Lookup) : Expr w → Nat → Bits × Cnf
  | .input i, _ => match get i with
    | some (_, l) => (l, [])
    | none => ([], [])
  | .lit x, _ => ((List.range w).map fun k => constant (x.getLsbD k), [])
  | .inv x, b => let a := blast get x b; ((List.range w).map fun k => flip (at_ a.1 k), a.2)
  | .bin op x y, b =>
    let p := blast get x b
    let q := blast get y (b + size x)
    let r := bin op w (b + size x + size y) (at_ p.1) (at_ q.1)
    (r.1, p.2 ++ (q.2 ++ r.2))
  | .mux s x y, b =>
    let c := blast get s b
    let p := blast get x (b + size s)
    let q := blast get y (b + size s + size x)
    let r := word w fun k => mkMux (b + size s + size x + size y + k) (at_ c.1 0) (at_ p.1 k) (at_ q.1 k)
    (r.1, c.2 ++ (p.2 ++ (q.2 ++ r.2)))
  | @Expr.cat m n x y, b =>
    let p := blast get x b
    let q := blast get y (b + size x)
    ((List.range (m+n)).map fun k => if k < n then at_ q.1 k else at_ p.1 (k - n), p.2 ++ q.2)
  | .slice lo x, b => let a := blast get x b; ((List.range w).map fun k => at_ a.1 (lo + k), a.2)
  | @Expr.cmp n op x y, b =>
    let p := blast get x b
    let q := blast get y (b + size x)
    let r := cmp op n (b + size x + size y) (at_ p.1) (at_ q.1)
    ([r.1], p.2 ++ (q.2 ++ r.2))
  | @Expr.zext m _ x, b =>
    let a := blast get x b
    ((List.range w).map fun k => if k < m then at_ a.1 k else 0, a.2)
  | @Expr.sext m _ x, b =>
    let a := blast get x b
    ((List.range w).map fun k => if k < m then at_ a.1 k else at_ a.1 (m-1), a.2)

/-- Every table entry gives the literals of its wire. -/
def Fits (v : Valuation) (get : Lookup) (env : Env) : Prop :=
  ∀ i w l, get i = some (w, l) → Rep v (env w i) l

theorem Rep.map {v : Valuation} (zero : v 0 = false) {x : BitVec w} {f : Nat → Nat}
    (h : ∀ k, k < w → lit v (f k) = x.getLsbD k) : Rep v x ((List.range w).map f) := by
  have p := (word_sound zero (f := fun k => (f k, [])) (fun k hk => ⟨h k hk, .nil⟩)).1
  simpa [word] using p

theorem not_getLsbD {y : BitVec w} {k : Nat} (h : k < w) : (~~~y).getLsbD k = !(y.getLsbD k) := by simp [h]

theorem less_good {v : Valuation} (zero : v 0 = false) {x y : BitVec w} {a b : Nat → Nat} {o : Nat}
    (ha : ∀ k, lit v (a k) = x.getLsbD k) (hb : ∀ k, lit v (b k) = y.getLsbD k) (signed : Bool)
    (own : ∀ i, i < 3*w + 2 → v (o + i) = meanLess x y i) :
    Good v (less signed w o a b) (if signed then (x.msb ^^ y.msb) ^^ x.ult y else x.ult y) := by
  have one : lit v 1 = true := lit_one zero
  have sums : ∀ i, i < 3*w → v (o + i) = sumMean x (~~~y) true i := by
    intro i hi; rw [own i (by omega), meanLess, ite_eq_left hi]
  have hb' : ∀ k, k < w → lit v (flip (b k)) = (~~~y).getLsbD k := by
    intro k hk; rw [lit_flip, hb, not_getLsbD hk]
  have chain : Sat v (word w (sumAt o a (fun k => flip (b k)) 1)).2 := by
    refine (word_sound zero (x := x + ~~~y + BitVec.setWidth w (BitVec.ofBool true)) ?_).2
    intro k hk
    rw [BitVec.getLsbD_add_add_bool hk, ← Bool.xor_assoc]
    exact sumAt_good zero one (fun k _ => ha k) hb' sums k hk
  have carry := carryAt_good (o := o) one w (fun k _ => ha k) hb' (by
    intro j hj
    rw [Nat.add_assoc, sums _ (by omega)]
    have p : (3*j+2)/3 = j := by omega
    have q : (3*j+2)%3 = 2 := by omega
    simp [sumMean, p, q])
  have under : lit v (flip (carryAt o a (fun k => flip (b k)) 1 w).1) = x.ult y := by
    rw [lit_flip, carry.1, BitVec.ult_eq_not_carry]
  unfold less
  cases signed
  · exact ⟨under, chain⟩
  · have msb : ∀ z : BitVec w, z.msb = z.getLsbD (w-1) := fun z => BitVec.msb_eq_getLsbD_last z
    have signs := mkXor_good zero (o := o + 3*w) (ha (w-1)) (hb (w-1)) (by
      rw [own _ (by omega), meanLess, ite_eq_right (by omega), ite_eq_left rfl, msb, msb])
    have r := mkXor_good zero (o := o + 3*w + 1) signs.1 under (by
      rw [Nat.add_assoc, own _ (by omega), meanLess, ite_eq_right (by omega), ite_eq_right (by omega), msb, msb])
    simp only [ite_true, msb]
    exact ⟨r.1, (chain.append signs.2).append r.2⟩

theorem cmp_good {v : Valuation} (zero : v 0 = false) (op : Cmp) {x y : BitVec w} {a b : Nat → Nat} {o : Nat}
    (ha : ∀ k, lit v (a k) = x.getLsbD k) (hb : ∀ k, lit v (b k) = y.getLsbD k)
    (own : ∀ i, i < ownCmp op w → v (o + i) = meanCmp op x y i) :
    Rep v (op.apply x y) [(cmp op w o a b).1] ∧ Sat v (cmp op w o a b).2 := by
  have lift : ∀ {g : Nat × Cnf} {c : Bool}, Good v g c → Rep v (BitVec.ofBool c) [g.1] ∧ Sat v g.2 := by
    intro g c h
    refine ⟨fun k => ?_, h.2⟩
    cases k with
    | zero => simpa [at_] using h.1
    | succ k => simpa [at_] using lit_zero zero
  cases op <;> simp only [cmp, Cmp.apply]
  case eq =>
    have g := sameAt_good zero ha hb w own
    have e : (x == y) = decide (∀ k, k < w → x.getLsbD k = y.getLsbD k) := by
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h _ _ => by rw [h], fun h => BitVec.eq_of_getLsbD_eq fun k hk => h k hk⟩
    rw [e]
    exact lift (g := (_, sameAll o a b w)) ⟨g.1, sameAll_sat zero ha hb w own⟩
  case ult => exact lift (less_good zero ha hb false own)
  case ule => rw [BitVec.ule_eq_not_ult]; exact lift (negate_good (less_good zero hb ha false own))
  case slt =>
    have g := less_good zero ha hb true own
    have e : x.slt y = ((x.msb ^^ y.msb) ^^ x.ult y) := by rw [BitVec.slt_eq_ult]
    rw [e]; exact lift g
  case sle =>
    have g := negate_good (less_good zero hb ha true own)
    have e : x.sle y = !((y.msb ^^ x.msb) ^^ y.ult x) := by
      rw [BitVec.sle_eq_not_slt, BitVec.slt_eq_ult]
    rw [e]; exact lift g

theorem bin_good {v : Valuation} (zero : v 0 = false) (op : Binary) {x y : BitVec w} {a b : Nat → Nat} {o : Nat}
    (ha : ∀ k, lit v (a k) = x.getLsbD k) (hb : ∀ k, lit v (b k) = y.getLsbD k)
    (own : ∀ i, i < ownBin op w → v (o + i) = meanBin op x y i) :
    Rep v (op.apply x y) (bin op w o a b).1 ∧ Sat v (bin op w o a b).2 := by
  have count : ∀ k, lit v (b k) = y.toNat.testBit k := fun k => hb k
  have z := lit_zero zero
  cases op <;> simp only [bin, Binary.apply]
  case and =>
    exact word_sound zero fun k hk => by
      rw [BitVec.getLsbD_and]; exact mkAnd_good zero (ha k) (hb k) (own k hk)
  case or =>
    exact word_sound zero fun k hk => by
      rw [BitVec.getLsbD_or]; exact mkOr_good zero (ha k) (hb k) (own k hk)
  case xor =>
    exact word_sound zero fun k hk => by
      rw [BitVec.getLsbD_xor]; exact mkXor_good zero (ha k) (hb k) (own k hk)
  case add =>
    exact word_sound zero fun k hk => by
      rw [BitVec.getLsbD_add hk, ← Bool.xor_assoc]
      exact sumAt_good zero z (fun k _ => ha k) (fun k _ => hb k) own k hk
  case sub =>
    refine word_sound zero fun k hk => ?_
    have e : x - y = x + ~~~y + BitVec.setWidth w (BitVec.ofBool true) := by
      rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp
    rw [e, BitVec.getLsbD_add_add_bool hk, ← Bool.xor_assoc]
    exact sumAt_good zero (lit_one zero) (fun k _ => ha k)
      (fun k hk => by rw [lit_flip, hb, not_getLsbD hk]) own k hk
  case shl =>
    refine ⟨(word_sound zero (f := stage o true w a b 0 w) fun k hk => ?_).1,
      shiftAll_sat zero (fun k _ => ha k) count z own⟩
    have g := stage_good zero (fun k _ => ha k) count z w own k hk
    rw [Nat.mod_eq_of_lt y.isLt] at g
    have e : (x <<< y.toNat).getLsbD k = moved true w x.getLsbD false y.toNat k := by
      rw [BitVec.getLsbD_shiftLeft]; by_cases h : k < y.toNat <;> simp [moved, h, hk]
    rw [e]; exact g
  case lshr =>
    refine ⟨(word_sound zero (f := stage o false w a b 0 w) fun k hk => ?_).1,
      shiftAll_sat zero (fun k _ => ha k) count z own⟩
    have g := stage_good zero (fun k _ => ha k) count z w own k hk
    rw [Nat.mod_eq_of_lt y.isLt] at g
    have e : (x >>> y.toNat).getLsbD k = moved false w x.getLsbD false y.toNat k := by
      rw [BitVec.getLsbD_ushiftRight]
      by_cases h : y.toNat + k < w
      · simp [moved, h]
      · simp only [moved, h, Bool.false_eq_true, ite_false]; exact BitVec.getLsbD_of_ge _ _ (by omega)
    rw [e]; exact g
  case ashr =>
    have f : lit v (a (w-1)) = x.msb := by rw [ha, BitVec.msb_eq_getLsbD_last]
    refine ⟨(word_sound zero (f := stage o false w a b (a (w-1)) w) fun k hk => ?_).1,
      shiftAll_sat zero (fun k _ => ha k) count f own⟩
    have g := stage_good zero (fun k _ => ha k) count f w own k hk
    rw [Nat.mod_eq_of_lt y.isLt] at g
    have e : (x.sshiftRight y.toNat).getLsbD k = moved false w x.getLsbD x.msb y.toNat k := by
      rw [BitVec.getLsbD_sshiftRight]
      have : ¬ w ≤ k := by omega
      simp [moved, this]
    rw [e]; exact g
  all_goals
    exact word_sound zero fun k hk => ⟨by rw [lit_two_mul, own k hk]; rfl, .nil⟩

theorem blast_sound {v : Valuation} (zero : v 0 = false) {get : Lookup} {env : Env} (fits : Fits v get env)
    (e : Expr w) (b : Nat) (ok : ready get e = true)
    (own : ∀ i, i < size e → v (b + i) = mean env e i) :
    Rep v (e.eval env) (blast get e b).1 ∧ Sat v (blast get e b).2 := by
  induction e generalizing b with
  | input i =>
    simp only [ready] at ok
    simp only [blast, Expr.eval]
    split at ok
    · next m l h => have := of_decide_eq_true ok; subst this; exact ⟨fits _ _ _ h, .nil⟩
    · cases ok
  | lit x => exact ⟨Rep.map zero fun k _ => constant_lit zero _, .nil⟩
  | inv x ih =>
    have h := ih b ok own
    exact ⟨Rep.map zero fun k hk => by rw [lit_flip, h.1 k, Expr.eval, not_getLsbD hk], h.2⟩
  | bin op x y hx hy =>
    simp only [ready, Bool.and_eq_true] at ok
    simp only [size] at own
    have p := hx b ok.1 (fun i h => by rw [own i (by omega), mean, ite_eq_left h])
    have q := hy (b + size x) ok.2 (fun i h => by
      rw [Nat.add_assoc, own _ (by omega), mean, ite_eq_right (by omega)]
      have : size x + i - size x = i := by omega
      rw [this, ite_eq_left h])
    have r := bin_good zero op (o := b + size x + size y) p.1 q.1 (fun i h => by
      have e : b + size x + size y + i = b + (size x + size y + i) := by omega
      rw [e, own _ (by omega), mean, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; omega)
    exact ⟨r.1, p.2.append (q.2.append r.2)⟩
  | mux s x y hs hx hy =>
    simp only [ready, Bool.and_eq_true] at ok
    simp only [size] at own
    have c := hs b ok.1.1 (fun i h => by rw [own i (by omega), mean, ite_eq_left h])
    have p := hx (b + size s) ok.1.2 (fun i h => by
      rw [Nat.add_assoc, own _ (by omega), mean, ite_eq_right (by omega)]
      have : size s + i - size s = i := by omega
      rw [this, ite_eq_left h])
    have q := hy (b + size s + size x) ok.2 (fun i h => by
      have e : b + size s + size x + i = b + (size s + size x + i) := by omega
      rw [e, own _ (by omega), mean, ite_eq_right (by omega), ite_eq_right (by omega)]
      have : size s + size x + i - size s - size x = i := by omega
      rw [this, ite_eq_left h])
    have sel : (s.eval env).getLsbD 0 = decide (s.eval env = 1) := by
      generalize s.eval env = b; revert b; decide
    have r := word_sound zero (x := (Expr.mux s x y).eval env)
      (f := fun k => mkMux (b + size s + size x + size y + k) (at_ (blast get s b).1 0)
        (at_ (blast get x (b + size s)).1 k) (at_ (blast get y (b + size s + size x)).1 k)) (fun k hk => by
      have e : ((Expr.mux s x y).eval env).getLsbD k =
          if (s.eval env).getLsbD 0 then (x.eval env).getLsbD k else (y.eval env).getLsbD k := by
        rw [sel]; simp only [Expr.eval]
        by_cases g : s.eval env = 1
        · simp only [g, decide_true, ite_true]
        · simp only [g, decide_false, ite_false, Bool.false_eq_true]
      rw [e]
      refine mkMux_good zero (c.1 0) (p.1 k) (q.1 k) ?_
      have g : b + size s + size x + size y + k = b + (size s + size x + size y + k) := by omega
      rw [g, own _ (by omega), mean, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ← e]
      simp only [Expr.eval]
      congr 1; omega)
    exact ⟨r.1, c.2.append (p.2.append (q.2.append r.2))⟩
  | @cat m n x y hx hy =>
    simp only [ready, Bool.and_eq_true] at ok
    simp only [size] at own
    have p := hx b ok.1 (fun i h => by rw [own i (by omega), mean, ite_eq_left h])
    have q := hy (b + size x) ok.2 (fun i h => by
      rw [Nat.add_assoc, own _ (by omega), mean, ite_eq_right (by omega)]
      congr 1; omega)
    refine ⟨Rep.map zero fun k _ => ?_, p.2.append q.2⟩
    simp only [Expr.eval, BitVec.getLsbD_append]
    by_cases g : k < n
    · simpa [g] using q.1 k
    · simpa [g] using p.1 (k - n)
  | @slice m w lo x ih =>
    have h := ih b ok own
    refine ⟨Rep.map zero fun k hk => ?_, h.2⟩
    have e : ((x.eval env).extractLsb' lo w).getLsbD k = (x.eval env).getLsbD (lo + k) := by
      rw [BitVec.getLsbD_extractLsb']; simp [hk]
    simp only [Expr.eval, e]; exact h.1 _
  | @cmp n op x y hx hy =>
    simp only [ready, Bool.and_eq_true] at ok
    simp only [size] at own
    have p := hx b ok.1 (fun i h => by rw [own i (by omega), mean, ite_eq_left h])
    have q := hy (b + size x) ok.2 (fun i h => by
      rw [Nat.add_assoc, own _ (by omega), mean, ite_eq_right (by omega)]
      have : size x + i - size x = i := by omega
      rw [this, ite_eq_left h])
    have r := cmp_good zero op (o := b + size x + size y) p.1 q.1 (fun i h => by
      have e : b + size x + size y + i = b + (size x + size y + i) := by omega
      rw [e, own _ (by omega), mean, ite_eq_right (by omega), ite_eq_right (by omega)]
      congr 1; omega)
    exact ⟨r.1, p.2.append (q.2.append r.2)⟩
  | @zext m w x ih =>
    have h := ih b ok own
    refine ⟨Rep.map zero fun k hk => ?_, h.2⟩
    simp only [Expr.eval, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    split
    · exact h.1 k
    · rw [lit_zero zero, BitVec.getLsbD_of_ge _ _ (by omega)]
  | @sext m w x ih =>
    have h := ih b ok own
    refine ⟨Rep.map zero fun k hk => ?_, h.2⟩
    simp only [Expr.eval, BitVec.getLsbD_signExtend, hk, decide_true, Bool.true_and]
    split
    · exact h.1 k
    · rw [BitVec.msb_eq_getLsbD_last]; exact h.1 _

end Verilog2Lean.Blast
