import Verilog2Lean.Trie
import Verilog2Lean.Netlist

/-!
Exhaustive proofs by bit-parallel evaluation.

A column is a natural number whose bit r is the value of one wire bit under
assignment r. One pass of word operations on columns evaluates a circuit for
every assignment of its free bits together. Lean's kernel evaluates these
operations on natural number literals directly, so a check over 2^16
assignments costs a few big-number operations per gate.

A wire bit without a column is unknown to the checker and can only make a
check fail. Any internal wire may be treated as free. That widens the set of
assignments, so success still covers every real execution.
-/
namespace Verilog2Lean.Sweep
open Circuit

abbrev Col := Option Nat
abbrev Word := List Col
abbrev Table := Trie (Nat × Word)

/-- A present column gives the right value at the assignment of interest. -/
def Sound (r : Nat) (c : Col) (b : Bool) : Prop := ∀ t, c = some t → t.testBit r = b

def Rep (r : Nat) (x : BitVec w) (l : Word) : Prop :=
  ∀ k, Sound r (l.getD k none) (x.getLsbD k)

def tab (w : Nat) (f : Nat → Col) : Word := (List.range w).map f

theorem tab_getD (w : Nat) (f : Nat → Col) (k : Nat) :
    (tab w f).getD k none = if k < w then f k else none := by
  unfold tab
  by_cases h : k < w <;> simp [List.getD_eq_getElem?_getD, h]

theorem Rep.tab {r : Nat} {x : BitVec w} {f : Nat → Col}
    (h : ∀ k, k < w → Sound r (f k) (x.getLsbD k)) : Rep r x (tab w f) := by
  intro k
  rw [tab_getD]
  split
  · exact h k ‹_›
  · intro t ht; simp at ht

theorem Rep.nil {r : Nat} {x : BitVec w} : Rep r x [] := by
  intro k t ht; simp at ht

section Columns
variable (full : Nat)

def const (b : Bool) : Col := some (if b then full else 0)
def neg (a : Col) : Col := a.map (full ^^^ ·)

def both : Col → Col → Col
  | some a, some b => some (a &&& b)
  | some a, none => if a = 0 then some 0 else none
  | none, some b => if b = 0 then some 0 else none
  | none, none => none

def either (a b : Col) : Col := neg full (both (neg full a) (neg full b))

def differ : Col → Col → Col
  | some a, some b => some (a ^^^ b)
  | _, _ => none

def pick (s t e : Col) : Col :=
  match s with
  | none => none
  | some s => if s = full then t else if s = 0 then e else
    match t, e with
    | some t, some e => some ((s &&& t) ||| ((full ^^^ s) &&& e))
    | _, _ => none

def majority (a b c : Col) : Col := either full (both a b) (both c (either full a b))

def carries (a b : Nat → Col) (c : Bool) : Nat → Col
  | 0 => const full c
  | n+1 => majority full (a n) (b n) (carries a b c n)

def agree (a b : Nat → Col) : Nat → Col
  | 0 => const full true
  | n+1 => both (neg full (differ (a n) (b n))) (agree a b n)

variable {full} {r : Nat} (hr : full.testBit r = true)
include hr

theorem const_sound (b : Bool) : Sound r (const full b) b := by
  intro t h; cases b <;> simp_all [const] <;> subst h <;> simp_all

theorem neg_sound {a : Col} {x : Bool} (h : Sound r a x) : Sound r (neg full a) (!x) := by
  intro t ht
  cases a with
  | none => simp [neg] at ht
  | some a => simp [neg] at ht; subst ht; simp [hr, h a rfl]

omit hr in
theorem both_sound {a b : Col} {x y : Bool} (ha : Sound r a x) (hb : Sound r b y) :
    Sound r (both a b) (x && y) := by
  intro t ht
  cases a with
  | none =>
    cases b with
    | none => simp [both] at ht
    | some b =>
      simp only [both] at ht; split at ht
      · next z => cases ht; have := hb b rfl; simp_all
      · simp at ht
  | some a =>
    cases b with
    | none =>
      simp only [both] at ht; split at ht
      · next z => cases ht; have := ha a rfl; simp_all
      · simp at ht
    | some b => simp [both] at ht; subst ht; simp [ha a rfl, hb b rfl]

theorem either_sound {a b : Col} {x y : Bool} (ha : Sound r a x) (hb : Sound r b y) :
    Sound r (either full a b) (x || y) := by
  have h := neg_sound hr (both_sound (neg_sound hr ha) (neg_sound hr hb))
  simpa [either] using h

omit hr in
theorem differ_sound {a b : Col} {x y : Bool} (ha : Sound r a x) (hb : Sound r b y) :
    Sound r (differ a b) (x ^^ y) := by
  intro t ht
  cases a <;> cases b <;> simp [differ] at ht
  subst ht; simp [ha _ rfl, hb _ rfl]

theorem pick_sound {s t e : Col} {b x y : Bool} (hs : Sound r s b) (ht : Sound r t x)
    (he : Sound r e y) : Sound r (pick full s t e) (if b then x else y) := by
  intro v hv
  cases s with
  | none => simp [pick] at hv
  | some s =>
    have hb := hs s rfl
    simp only [pick] at hv
    split at hv
    · next h => subst h; rw [hr] at hb; subst hb; simpa using ht v hv
    · split at hv
      · next h => subst h; simp at hb; subst hb; simpa using he v hv
      · cases t <;> cases e <;> simp at hv
        subst hv
        have h1 := ht _ rfl
        have h2 := he _ rfl
        cases b <;> simp [hb, hr, h1, h2]

theorem majority_sound {a b c : Col} {x y z : Bool} (ha : Sound r a x) (hb : Sound r b y)
    (hc : Sound r c z) : Sound r (majority full a b c) (Bool.atLeastTwo x y z) := by
  have h := either_sound hr (both_sound ha hb) (both_sound hc (either_sound hr ha hb))
  have e : Bool.atLeastTwo x y z = (x && y || z && (x || y)) := by
    cases x <;> cases y <;> cases z <;> rfl
  rw [e]; exact h

theorem carries_sound {x y : BitVec w} {a b : Nat → Col} (c : Bool)
    (ha : ∀ k, Sound r (a k) (x.getLsbD k)) (hb : ∀ k, Sound r (b k) (y.getLsbD k)) (n : Nat) :
    Sound r (carries full a b c n) (BitVec.carry n x y c) := by
  induction n with
  | zero => rw [BitVec.carry_zero]; exact const_sound hr c
  | succ n ih => rw [BitVec.carry_succ]; exact majority_sound hr (ha n) (hb n) ih

theorem agree_sound {x y : BitVec w} {a b : Nat → Col}
    (ha : ∀ k, Sound r (a k) (x.getLsbD k)) (hb : ∀ k, Sound r (b k) (y.getLsbD k)) (n : Nat) :
    Sound r (agree full a b n) (decide (∀ k, k < n → x.getLsbD k = y.getLsbD k)) := by
  induction n with
  | zero => simpa [agree] using const_sound hr true
  | succ n ih =>
    have h := both_sound (neg_sound hr (differ_sound (ha n) (hb n))) ih
    have e : decide (∀ k, k < n+1 → x.getLsbD k = y.getLsbD k) =
        (!(x.getLsbD n ^^ y.getLsbD n) && decide (∀ k, k < n → x.getLsbD k = y.getLsbD k)) := by
      rw [Bool.eq_iff_iff]
      have same : ∀ p q : Bool, (p ^^ q) = false ↔ p = q := by decide
      simp only [decide_eq_true_eq, Bool.and_eq_true, Bool.not_eq_true', same]
      constructor
      · exact fun h => ⟨h n (Nat.lt_succ_self n), fun k hk => h k (Nat.lt_succ_of_lt hk)⟩
      · intro ⟨h, t⟩ k hk
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | h'
        · exact t k h'
        · subst h'; exact h
    rw [e]; exact h

end Columns

def shiftBy : Expr w → Option Nat
  | .lit v => some v.toNat
  | _ => none

theorem shiftBy_eval {e : Expr w} {n : Nat} (h : shiftBy e = some n) (env : Env) :
    (e.eval env).toNat = n := by
  unfold shiftBy at h; split at h <;> simp_all [Expr.eval]

def binary (full : Nat) (op : Binary) (w : Nat) (a b : Nat → Col) (shift : Option Nat) : Word :=
  match op with
  | .and => tab w fun k => both (a k) (b k)
  | .or => tab w fun k => either full (a k) (b k)
  | .xor => tab w fun k => differ (a k) (b k)
  | .add => tab w fun k => differ (a k) (differ (b k) (carries full a b false k))
  | .sub => tab w fun k =>
      differ (a k) (differ (neg full (b k)) (carries full a (fun k => neg full (b k)) true k))
  | .shl => match shift with
    | some n => tab w fun k => if k < n then some 0 else a (k - n)
    | none => []
  | .lshr => match shift with
    | some n => tab w fun k => if n + k < w then a (n + k) else some 0
    | none => []
  | _ => []

def compare (full : Nat) (op : Cmp) (w : Nat) (a b : Nat → Col) : Col :=
  let below (x y : Nat → Col) := neg full (carries full x (fun k => neg full (y k)) true w)
  let signs := differ (a (w-1)) (b (w-1))
  match op with
  | .eq => agree full a b w
  | .ult => below a b
  | .ule => neg full (below b a)
  | .slt => if w = 0 then none else differ signs (below a b)
  | .sle => if w = 0 then none else neg full (differ signs (below b a))

def sweep (full : Nat) (t : Table) : Expr w → Word
  | .input i => match t.get i with
    | some (m, l) => if m = w then l else []
    | none => []
  | .lit v => tab w fun k => const full (v.getLsbD k)
  | .inv x => let a := sweep full t x; tab w fun k => neg full (a.getD k none)
  | .bin op x y =>
    let a := sweep full t x
    let b := sweep full t y
    binary full op w (a.getD · none) (b.getD · none) (shiftBy y)
  | .mux s x y =>
    let c := (sweep full t s).getD 0 none
    let a := sweep full t x
    let b := sweep full t y
    tab w fun k => pick full c (a.getD k none) (b.getD k none)
  | @Expr.cat _ n hi lo =>
    let a := sweep full t hi
    let b := sweep full t lo
    tab w fun k => if k < n then b.getD k none else a.getD (k - n) none
  | .slice lo x => let a := sweep full t x; tab w fun k => a.getD (lo + k) none
  | @Expr.cmp n op x y =>
    let a := sweep full t x
    let b := sweep full t y
    [compare full op n (a.getD · none) (b.getD · none)]
  | @Expr.zext m _ x =>
    let a := sweep full t x
    tab w fun k => if k < m then a.getD k none else some 0
  | @Expr.sext m _ x =>
    let a := sweep full t x
    if m = 0 then [] else tab w fun k => if k < m then a.getD k none else a.getD (m-1) none

/-- Every table entry describes the environment at assignment r. -/
def Fits (r : Nat) (t : Table) (env : Env) : Prop :=
  ∀ i w l, t.get i = some (w, l) → Rep r (env w i) l

theorem below_sound {full r : Nat} (hr : full.testBit r = true) {x y : BitVec w} {a b : Nat → Col}
    (ha : ∀ k, Sound r (a k) (x.getLsbD k)) (hb : ∀ k, Sound r (b k) (y.getLsbD k)) :
    Sound r (neg full (carries full a (fun k => neg full (b k)) true w)) (x.ult y) := by
  rw [BitVec.ult_eq_not_carry]
  apply neg_sound hr
  -- The complement differs from ~~~y above the width, where no carry looks.
  have key : ∀ n, n ≤ w → Sound r (carries full a (fun k => neg full (b k)) true n)
      (BitVec.carry n x (~~~y) true) := by
    intro n hn
    induction n with
    | zero => rw [BitVec.carry_zero]; exact const_sound hr true
    | succ n ih =>
      rw [BitVec.carry_succ]
      refine majority_sound hr (ha n) ?_ (ih (by omega))
      have : (~~~y).getLsbD n = !(y.getLsbD n) := by simp; omega
      rw [this]; exact neg_sound hr (hb n)
  exact key w (Nat.le_refl w)

theorem binary_sound {full r : Nat} (hr : full.testBit r = true) (op : Binary) {x y : BitVec w}
    {a b : Nat → Col} {shift : Option Nat} (hs : ∀ n, shift = some n → y.toNat = n)
    (ha : ∀ k, Sound r (a k) (x.getLsbD k)) (hb : ∀ k, Sound r (b k) (y.getLsbD k)) :
    Rep r (op.apply x y) (binary full op w a b shift) := by
  have zero : ∀ {b}, b = false → Sound r (some 0) b := by
    intro b h t ht; cases ht; simp [h]
  cases op <;> simp only [binary, Binary.apply]
  case and => exact .tab fun k _ => by rw [BitVec.getLsbD_and]; exact both_sound (ha k) (hb k)
  case or => exact .tab fun k _ => by rw [BitVec.getLsbD_or]; exact either_sound hr (ha k) (hb k)
  case xor => exact .tab fun k _ => by rw [BitVec.getLsbD_xor]; exact differ_sound (ha k) (hb k)
  case add =>
    exact .tab fun k hk => by
      rw [BitVec.getLsbD_add hk]
      exact differ_sound (ha k) (differ_sound (hb k) (carries_sound hr false ha hb k))
  case sub =>
    refine .tab fun k hk => ?_
    have e : x - y = x + ~~~y + BitVec.setWidth w (BitVec.ofBool true) := by
      rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
      congr 2
      apply BitVec.eq_of_toNat_eq
      simp
    rw [e, BitVec.getLsbD_add_add_bool hk]
    have n : ∀ k, k < w → (~~~y).getLsbD k = !(y.getLsbD k) := by intro k hk; simp [hk]
    rw [n k hk]
    refine differ_sound (ha k) (differ_sound (neg_sound hr (hb k)) ?_)
    have key : ∀ j, j ≤ w → Sound r (carries full a (fun k => neg full (b k)) true j)
        (BitVec.carry j x (~~~y) true) := by
      intro j hj
      induction j with
      | zero => rw [BitVec.carry_zero]; exact const_sound hr true
      | succ j ih =>
        rw [BitVec.carry_succ, n j (by omega)]
        exact majority_sound hr (ha j) (neg_sound hr (hb j)) (ih (by omega))
    exact key k (by omega)
  case shl =>
    cases shift with
    | none => exact .nil
    | some n =>
      refine .tab fun k hk => ?_
      rw [hs n rfl, BitVec.getLsbD_shiftLeft]
      split
      · exact zero (by simp; omega)
      · have : (decide (k < w) && !decide (k < n) && x.getLsbD (k - n)) = x.getLsbD (k - n) := by
          simp; omega
        rw [this]; exact ha _
  case lshr =>
    cases shift with
    | none => exact .nil
    | some n =>
      refine .tab fun k hk => ?_
      rw [hs n rfl, BitVec.getLsbD_ushiftRight]
      split
      · exact ha _
      · exact zero (BitVec.getLsbD_of_ge _ _ (by omega))
  all_goals exact .nil

theorem compare_sound {full r : Nat} (hr : full.testBit r = true) (op : Cmp) {x y : BitVec w}
    {a b : Nat → Col}
    (ha : ∀ k, Sound r (a k) (x.getLsbD k)) (hb : ∀ k, Sound r (b k) (y.getLsbD k)) :
    Rep r (op.apply x y) [compare full op w a b] := by
  have lift : ∀ {c : Col} {v : Bool}, Sound r c v → Rep r (BitVec.ofBool v) [c] := by
    intro c v h k
    cases k with
    | zero => simpa using h
    | succ k => intro t ht; simp at ht
  have msb : w ≠ 0 → ∀ z : BitVec w, z.msb = z.getLsbD (w-1) := fun _ z => BitVec.msb_eq_getLsbD_last z
  cases op <;> simp only [Cmp.apply, compare] <;> apply lift
  case eq =>
    have h := agree_sound hr ha hb w
    have e : (x == y) = decide (∀ k, k < w → x.getLsbD k = y.getLsbD k) := by
      rw [Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq]
      exact ⟨fun h _ _ => by rw [h], fun h => BitVec.eq_of_getLsbD_eq fun k hk => h k hk⟩
    rw [e]; exact h
  case ult => exact below_sound hr ha hb
  case ule => rw [BitVec.ule_eq_not_ult]; exact neg_sound hr (below_sound hr hb ha)
  case slt =>
    split
    · intro t ht; simp at ht
    · next h =>
      rw [BitVec.slt_eq_ult, msb h, msb h]
      exact differ_sound (differ_sound (ha _) (hb _)) (below_sound hr ha hb)
  case sle =>
    split
    · intro t ht; simp at ht
    · next h =>
      rw [BitVec.sle_eq_not_slt, BitVec.slt_eq_ult, msb h, msb h]
      have flip : (y.getLsbD (w-1) != x.getLsbD (w-1)) = (x.getLsbD (w-1) ^^ y.getLsbD (w-1)) := by
        cases x.getLsbD (w-1) <;> cases y.getLsbD (w-1) <;> rfl
      rw [flip]
      exact neg_sound hr (differ_sound (differ_sound (ha _) (hb _)) (below_sound hr hb ha))

theorem sweep_sound {full r : Nat} (hr : full.testBit r = true) {t : Table} {env : Env}
    (fits : Fits r t env) (e : Expr w) : Rep r (e.eval env) (sweep full t e) := by
  induction e with
  | input i =>
    simp only [sweep, Expr.eval]
    split
    · next m l h =>
      split
      · next eq => subst eq; exact fits _ _ _ h
      · exact .nil
    · exact .nil
  | lit v => exact .tab fun k _ => const_sound hr _
  | inv x ih =>
    exact .tab fun k hk => by
      have : (~~~(x.eval env)).getLsbD k = !((x.eval env).getLsbD k) := by simp [hk]
      simp only [Expr.eval, this]; exact neg_sound hr (ih k)
  | bin op x y hx hy => exact binary_sound hr op (fun n h => shiftBy_eval h env) hx hy
  | mux s x y hs hx hy =>
    refine .tab fun k _ => ?_
    have c : (s.eval env).getLsbD 0 = decide (s.eval env = 1) := by
      generalize s.eval env = b; revert b; decide
    have h := pick_sound hr (hs 0) (hx k) (hy k)
    rw [c] at h
    simp only [Expr.eval]
    by_cases b : s.eval env = 1
    · rw [ite_eq_left b]; rw [decide_eq_true b] at h; exact h
    · rw [ite_eq_right b]; rw [decide_eq_false b] at h; exact h
  | @cat m n hi lo hh hl =>
    refine .tab fun k _ => ?_
    simp only [Expr.eval, BitVec.getLsbD_append]
    by_cases b : k < n
    · simpa [b] using hl k
    · simpa [b] using hh (k - n)
  | @slice m w lo x ih =>
    refine .tab fun k hk => ?_
    have : ((x.eval env).extractLsb' lo w).getLsbD k = (x.eval env).getLsbD (lo + k) := by
      rw [BitVec.getLsbD_extractLsb']; simp [hk]
    simp only [Expr.eval, this]; exact ih _
  | cmp op x y hx hy => exact compare_sound hr op hx hy
  | @zext m w x ih =>
    refine .tab fun k hk => ?_
    simp only [Expr.eval, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and]
    split
    · exact ih k
    · intro t ht; cases ht; simp; exact BitVec.getLsbD_of_ge _ _ (by omega)
  | @sext m w x ih =>
    simp only [sweep]
    split
    · exact .nil
    · next h =>
      refine .tab fun k hk => ?_
      simp only [Expr.eval, BitVec.getLsbD_signExtend, hk, decide_true, Bool.true_and]
      split
      · exact ih k
      · rw [BitVec.msb_eq_getLsbD_last]; exact ih _

/-! ## Free bits -/

/-- Column of free bit k among n. Its bit r is bit k of r. -/
def pattern (k : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if k = n then (2 ^ 2 ^ n - 1) <<< 2 ^ n else pattern k n ||| (pattern k n <<< 2 ^ n)

theorem pattern_testBit (n k r : Nat) (hk : k < n) (hr : r < 2 ^ n) :
    (pattern k n).testBit r = r.testBit k := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    have p : 2 ^ (n+1) = 2 ^ n + 2 ^ n := by omega
    simp only [pattern]
    split
    · next e =>
      subst e
      rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      by_cases h : r < 2 ^ k
      · rw [Nat.testBit_lt_two_pow h]; simp; omega
      · have : r.testBit k = true := by
          have e : r = 2 ^ k + (r - 2 ^ k) := by omega
          rw [e, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]; rfl
        rw [this]; simp; omega
    · next e =>
      have hk' : k < n := by omega
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases h : r < 2 ^ n
      · rw [ih r hk' h]
        have : decide (r ≥ 2 ^ n) = false := by simp; omega
        rw [this]; simp
      · have low : (pattern k n).testBit r = false := by
          have bound : ∀ m, pattern k m < 2 ^ 2 ^ m := by
            intro m
            induction m with
            | zero => simp [pattern]
            | succ m im =>
              have q : 2 ^ (m+1) = 2 ^ m + 2 ^ m := by omega
              simp only [pattern]
              split
              · rw [Nat.shiftLeft_eq, q, Nat.pow_add]
                exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by omega)) (Nat.two_pow_pos _)
              · apply Nat.or_lt_two_pow
                · exact Nat.lt_of_lt_of_le im (Nat.pow_le_pow_right (by omega) (by rw [q]; exact Nat.le_add_right _ _))
                · rw [Nat.shiftLeft_eq, q, Nat.pow_add]
                  exact Nat.mul_lt_mul_of_pos_right im (Nat.two_pow_pos _)
          exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (bound n)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        have e : r = 2 ^ n + (r - 2 ^ n) := by omega
        rw [low, ih (r - 2 ^ n) hk' (by omega)]
        have ge : decide (r ≥ 2 ^ n) = true := by simp; omega
        rw [ge, Bool.false_or, Bool.true_and]
        conv => rhs; rw [e]
        rw [Nat.testBit_two_pow_add_gt hk']

/-- A free bit is one position of one wire. Its index is its place in the list. -/
structure Bit where
  width : Nat
  id : Nat
  pos : Nat
  deriving DecidableEq

def Bit.read (b : Bit) (env : Env) : Bool := (env b.width b.id).getLsbD b.pos

def row (bits : List Bit) (env : Env) : Nat :=
  (BitVec.ofBoolListLE (bits.map (·.read env))).toNat

theorem row_lt (bits : List Bit) (env : Env) : row bits env < 2 ^ bits.length := by
  have h := (BitVec.ofBoolListLE (bits.map (·.read env))).isLt
  simpa [row] using h

theorem row_testBit (bits : List Bit) (env : Env) (k : Nat) (hk : k < bits.length) :
    (row bits env).testBit k = (bits[k]).read env := by
  unfold row
  rw [← BitVec.getLsbD, BitVec.getLsbD_ofBoolListLE]
  simp [List.getD_eq_getElem?_getD, hk]

def ones (bits : List Bit) : Nat := 2 ^ 2 ^ bits.length - 1

/-- Columns of a wire whose listed bits are free. Other bits stay unknown. -/
def seed (bits : List Bit) (w id : Nat) : Word :=
  tab w fun k => (bits.findIdx? (· == ⟨w, id, k⟩)).map (pattern · bits.length)

theorem seed_sound (bits : List Bit) (env : Env) (w id : Nat) :
    Rep (row bits env) (env w id) (seed bits w id) := by
  refine .tab fun k _ t ht => ?_
  rw [Option.map_eq_some_iff] at ht
  obtain ⟨j, hj, rfl⟩ := ht
  rw [List.findIdx?_eq_some_iff_getElem] at hj
  obtain ⟨bound, hit, _⟩ := hj
  rw [pattern_testBit _ _ _ bound (row_lt _ _), row_testBit _ _ _ bound]
  have : bits[j] = ⟨w, id, k⟩ := by simpa using hit
  rw [this]; rfl

def plant (bits : List Bit) (wires : List (Nat × Nat)) : Table :=
  wires.foldl (fun t p => t.put p.2 (p.1, seed bits p.1 p.2)) .empty

theorem plant_fits (bits : List Bit) (wires : List (Nat × Nat)) (env : Env) :
    Fits (row bits env) (plant bits wires) env := by
  have key : ∀ (ws : List (Nat × Nat)) (t : Table), Fits (row bits env) t env →
      Fits (row bits env) (ws.foldl (fun t p => t.put p.2 (p.1, seed bits p.1 p.2)) t) env := by
    intro ws
    induction ws with
    | nil => exact fun _ h => h
    | cons p ps ih =>
      intro t h
      apply ih
      intro i w l found
      rw [Trie.get_put] at found
      split at found
      · next e => cases found; rw [← e]; exact seed_sound _ _ _ _
      · exact h i w l found
  exact key wires _ (by intro i w l h; simp at h)

/-- Give some one-bit wires a constant column. -/
def fix (full : Nat) (known : List (Nat × Bool)) (t : Table) : Table :=
  known.foldl (fun t p => t.put p.1 (1, [const full p.2])) t

theorem fix_fits {full r : Nat} (hr : full.testBit r = true) {env : Env}
    (known : List (Nat × Bool)) (holds : ∀ p ∈ known, env 1 p.1 = BitVec.ofBool p.2)
    {t : Table} (h : Fits r t env) : Fits r (fix full known t) env := by
  unfold fix
  induction known generalizing t with
  | nil => exact h
  | cons p ps ih =>
    apply ih (fun q hq => holds q (List.mem_cons_of_mem _ hq))
    intro i w l found
    rw [Trie.get_put] at found
    split at found
    · next e =>
      cases found
      rw [← e, holds p (List.mem_cons_self ..)]
      intro k
      cases k with
      | zero => simpa using const_sound hr p.2
      | succ k => intro t ht; simp at ht
    · exact h i w l found

/-! ## Wires of one cycle -/

def reads : Expr w → List (Nat × Nat)
  | .input i => [(w, i)]
  | .lit _ => []
  | .inv x | .slice _ x | .zext x | .sext x => reads x
  | .bin _ x y | .cmp _ x y | .cat x y => reads x ++ reads y
  | .mux s x y => reads s ++ reads x ++ reads y

theorem eval_reads (e : Expr w) {a b : Env} (h : ∀ p ∈ reads e, a p.1 p.2 = b p.1 p.2) :
    e.eval a = e.eval b := by
  induction e <;> simp_all [reads, Expr.eval]

def under (bound : Nat) : Expr w → Bool
  | .input i => decide (i < bound)
  | .lit _ => true
  | .inv x | .slice _ x | .zext x | .sext x => under bound x
  | .bin _ x y | .cmp _ x y | .cat x y => under bound x && under bound y
  | .mux s x y => under bound s && under bound x && under bound y

theorem eval_under (e : Expr w) {n : Nat} {a b : Env} (ok : under n e = true)
    (h : ∀ w i, i < n → a w i = b w i) : e.eval a = e.eval b := by
  induction e <;> simp_all [under, Expr.eval]

/-- Gate ids increase, and each gate reads only smaller ids. -/
def ordered (lo : Nat) : List Binding → Bool
  | [] => true
  | g :: gs => decide (lo ≤ g.id) && under g.id g.rhs && ordered (g.id + 1) gs

def run (gs : List Binding) (env : Env) : Env :=
  install (gs.map Binding.source) env (fun wires g => g.read wires)

theorem run_cons (g : Binding) (gs : List Binding) (env : Env) :
    run (g :: gs) env = run gs (write env g.width g.id (g.rhs.eval env).toNat) := rfl

theorem run_frame (gs : List Binding) {lo : Nat} (ok : ordered lo gs = true) (env : Env)
    (w i : Nat) (h : i < lo) : run gs env w i = env w i := by
  induction gs generalizing lo env with
  | nil => rfl
  | cons g gs ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
    rw [run_cons, ih ok.2 _ (by omega)]
    unfold write
    rw [ite_eq_right]
    intro e; cases e; omega

theorem run_fixed (gs : List Binding) {lo : Nat} (ok : ordered lo gs = true) (env : Env) :
    ∀ g ∈ gs, run gs env g.width g.id = g.rhs.eval (run gs env) := by
  induction gs generalizing lo env with
  | nil => intro g h; cases h
  | cons g gs ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro f hf
    rcases List.mem_cons.mp hf with e | h
    · subst e
      rw [run_cons, run_frame gs ok.2 _ _ _ (Nat.lt_succ_self _)]
      have : f.rhs.eval (run gs (write env f.width f.id (f.rhs.eval env).toNat)) = f.rhs.eval env := by
        apply eval_under _ ok.1.2
        intro w i hi
        rw [run_frame gs ok.2 _ _ _ (by omega)]
        unfold write
        rw [ite_eq_right]
        intro e; cases e; omega
      rw [this]; simp [write]
    · rw [run_cons]; exact ih ok.2 _ f h

/-- Evaluate the marked gates in order. A gate already in the table is free. -/
def grow (full : Nat) (gs : List Binding) (t : Table) : Table :=
  gs.foldl (fun t g => if (t.get g.id).isSome then t else t.put g.id (g.width, sweep full t g.rhs)) t

theorem grow_fits {full r : Nat} (hr : full.testBit r = true) {env : Env} (gs : List Binding)
    (fixed : ∀ g ∈ gs, env g.width g.id = g.rhs.eval env) {t : Table} (h : Fits r t env) :
    Fits r (grow full gs t) env := by
  unfold grow
  induction gs generalizing t with
  | nil => exact h
  | cons g gs ih =>
    apply ih (fun g hg => fixed g (List.mem_cons_of_mem _ hg))
    dsimp only
    split
    · exact h
    · intro i w l found
      rw [Trie.get_put] at found
      split at found
      · next e =>
        cases found; rw [← e, fixed g (List.mem_cons_self ..)]
        exact sweep_sound hr h g.rhs
      · exact h i w l found

/-- Columns of a result bank, for the marked rows only. -/
def bank (full : Nat) (mark : Nat → Bool) (rows : List Binding) (t : Table) : Table :=
  rows.foldl (fun o b => if mark b.id then o.put b.id (b.width, sweep full t b.rhs) else o) .empty

def results (rows : List Binding) (wires : Env) : Env :=
  install (rows.map Binding.source) zeros (fun _ b => b.read wires)

theorem bank_fits {full r : Nat} (hr : full.testBit r = true) (mark : Nat → Bool)
    (rows : List Binding) {t : Table} {wires : Env} (h : Fits r t wires) :
    Fits r (bank full mark rows t) (results rows wires) := by
  have key : ∀ (rows : List Binding) (o : Table) (env : Env),
      (∀ i w l, o.get i = some (w, l) → mark i = true ∧ Rep r (env w i) l) →
      ∀ i w l, (rows.foldl (fun o b => if mark b.id then o.put b.id (b.width, sweep full t b.rhs) else o) o).get i
        = some (w, l) →
        mark i = true ∧ Rep r (install (rows.map Binding.source) env (fun _ b => b.read wires) w i) l := by
    intro rows
    induction rows with
    | nil => exact fun _ _ h => h
    | cons b bs ih =>
      intro o env ho
      apply ih _ (write env b.width b.id (b.rhs.eval wires).toNat)
      intro i w l found
      dsimp only at found
      split at found
      · next marked =>
        rw [Trie.get_put] at found
        split at found
        · next e =>
          cases found; subst e
          refine ⟨marked, ?_⟩
          have : write env b.width b.id (b.rhs.eval wires).toNat b.width b.id = b.rhs.eval wires := by
            simp [write]
          rw [this]; exact sweep_sound hr h b.rhs
        · next e =>
          obtain ⟨m, p⟩ := ho i w l found
          refine ⟨m, ?_⟩
          unfold write; rw [ite_eq_right]; exact p
          intro c; cases c; exact e rfl
      · next unmarked =>
        obtain ⟨m, p⟩ := ho i w l found
        refine ⟨m, ?_⟩
        unfold write; rw [ite_eq_right]; exact p
        intro c; cases c; exact unmarked m
  intro i w l found
  exact (key rows .empty zeros (by intro i w l h; simp at h) i w l found).2

/-! ## The certificate -/

/-- What to prove and how to split it into finitely many cases.

`inv` is a condition on registers and `goal` a condition on outputs. `start`
lists one-bit inputs of the first cycle with their values, usually an active reset. -/
structure Certificate where
  bits : List Bit
  wires : List (Nat × Nat)
  gates : Trie Unit
  registers : Trie Unit
  outputs : Trie Unit
  lo : Nat
  inv : Expr 1
  start : List (Nat × Bool)
  goal : Expr 1

def marked (t : Trie Unit) (i : Nat) : Bool := (t.get i).isSome

/-- The inputs of a sample have the listed values. -/
def Certificate.Starts (c : Certificate) (u : Env) : Prop :=
  ∀ p ∈ c.start, u 1 p.1 = BitVec.ofBool p.2

/-- Every assignment that satisfies the first column satisfies the second. -/
def implies (full : Nat) (p q : Word) : Bool :=
  match either full (neg full (p.getD 0 none)) (q.getD 0 none) with
  | some c => c == full
  | none => false

theorem implies_sound {full r : Nat} (hr : full.testBit r = true) {p q : Word} {x y : BitVec 1}
    (ok : implies full p q = true) (hp : Rep r x p) (hq : Rep r y q) (h : x = 1) : y = 1 := by
  unfold implies at ok
  split at ok
  · next c e =>
    have s := either_sound hr (neg_sound hr (hp 0)) (hq 0) c e
    rw [beq_iff_eq.mp ok, hr, h] at s
    revert s; generalize y = z; revert z; decide
  · cases ok

structure Certificate.Shape (c : Certificate) (n : Netlist) : Prop where
  gates : ordered c.lo n.gates = true
  inv : ∀ p ∈ reads c.inv, p.2 < c.lo ∧ ∃ r ∈ n.next, (r.width, r.id) = p
  start : ∀ p ∈ c.start, p.1 < c.lo ∧ ∀ r ∈ n.next, r.id ≠ p.1

def Certificate.shape (c : Certificate) (n : Netlist) : Bool :=
  ordered c.lo n.gates &&
  (reads c.inv).all (fun p => decide (p.2 < c.lo) && n.next.any (fun r => (r.width, r.id) == p)) &&
  c.start.all (fun p => decide (p.1 < c.lo) && n.next.all (fun r => r.id != p.1))

theorem Certificate.shape_sound {c : Certificate} {n : Netlist} (h : c.shape n = true) : c.Shape n := by
  simp only [shape, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq,
    beq_iff_eq, bne_iff_ne] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

def Certificate.table (c : Certificate) (n : Netlist) (known : List (Nat × Bool)) : Table :=
  grow (ones c.bits) (n.gates.filter fun g => marked c.gates g.id)
    (fix (ones c.bits) known (plant c.bits c.wires))

def Certificate.after (c : Certificate) (n : Netlist) (known : List (Nat × Bool)) : Table :=
  bank (ones c.bits) (marked c.registers) n.next (c.table n known)

def Certificate.seen (c : Certificate) (n : Netlist) : Table :=
  bank (ones c.bits) (marked c.outputs) n.outputs (c.table n [])

/-- The invariant survives every edge. -/
def Certificate.kept (c : Certificate) (n : Netlist) : Bool :=
  c.shape n && implies (ones c.bits) (sweep (ones c.bits) (c.table n []) c.inv)
    (sweep (ones c.bits) (c.after n []) c.inv)

/-- One edge with the start inputs establishes the invariant from any state. -/
def Certificate.entered (c : Certificate) (n : Netlist) : Bool :=
  c.shape n && implies (ones c.bits) [const (ones c.bits) true]
    (sweep (ones c.bits) (c.after n c.start) c.inv)

/-- The invariant implies the goal on the outputs of the same cycle. -/
def Certificate.shown (c : Certificate) (n : Netlist) : Bool :=
  c.shape n && implies (ones c.bits) (sweep (ones c.bits) (c.table n []) c.inv)
    (sweep (ones c.bits) (c.seen n) c.goal)

section Meaning
variable (n : Netlist)

def wires (s u : Env) : Env :=
  run n.gates (install (n.next.map Binding.source) u (fun _ r => (s r.width r.id).toNat))

theorem step_eq (s u : Env) : n.step s u = results n.next (wires n s u) := rfl
theorem observe_eq (s u : Env) : n.observe s u = results n.outputs (wires n s u) := rfl

theorem loaded (rows : List Binding) (s u : Env) (w i : Nat) :
    install (rows.map Binding.source) u (fun _ r => (s r.width r.id).toNat) w i =
      if ∃ r ∈ rows, (r.width, r.id) = (w, i) then s w i else u w i := by
  have key : ∀ (rows : List Binding) (env : Env),
      install (rows.map Binding.source) env (fun _ r => (s r.width r.id).toNat) w i =
        if ∃ r ∈ rows, (r.width, r.id) = (w, i) then s w i else env w i := by
    intro rows
    induction rows with
    | nil => intro env; simp [install]
    | cons b bs ih =>
      intro env
      change install (bs.map Binding.source) (write env b.width b.id (s b.width b.id).toNat) _ w i = _
      rw [ih]
      by_cases tail : ∃ r ∈ bs, (r.width, r.id) = (w, i)
      · rw [ite_eq_left tail, ite_eq_left]
        obtain ⟨r, m, e⟩ := tail; exact ⟨r, List.mem_cons_of_mem _ m, e⟩
      · rw [ite_eq_right tail]
        by_cases head : (b.width, b.id) = (w, i)
        · rw [ite_eq_left ⟨b, List.mem_cons_self .., head⟩]
          cases head; simp [write]
        · rw [ite_eq_right]
          · unfold write; rw [ite_eq_right head]
          · rintro ⟨r, m, e⟩
            rcases List.mem_cons.mp m with h | h
            · subst h; exact head e
            · exact tail ⟨r, h, e⟩
  exact key rows u

variable {n} {c : Certificate}

theorem inv_wires (sh : c.Shape n) (s u : Env) : c.inv.eval (wires n s u) = c.inv.eval s := by
  apply eval_reads
  intro p hp
  obtain ⟨small, r, m, e⟩ := sh.inv p hp
  unfold wires
  rw [run_frame _ sh.gates _ _ _ small, loaded, ite_eq_left ⟨r, m, e⟩]

theorem start_wires (sh : c.Shape n) (s u : Env) (h : c.Starts u) :
    ∀ p ∈ c.start, wires n s u 1 p.1 = BitVec.ofBool p.2 := by
  intro p hp
  obtain ⟨small, other⟩ := sh.start p hp
  unfold wires
  rw [run_frame _ sh.gates _ _ _ small, loaded, ite_eq_right, h p hp]
  rintro ⟨r, m, e⟩
  exact other r m (congrArg Prod.snd e)

theorem table_fits (sh : c.Shape n) (s u : Env) (known : List (Nat × Bool))
    (holds : ∀ p ∈ known, wires n s u 1 p.1 = BitVec.ofBool p.2) :
    (ones c.bits).testBit (row c.bits (wires n s u)) = true ∧
    Fits (row c.bits (wires n s u)) (c.table n known) (wires n s u) := by
  have hr : (ones c.bits).testBit (row c.bits (wires n s u)) = true := by
    simp [ones, Nat.testBit_two_pow_sub_one, row_lt]
  exact ⟨hr, grow_fits hr _ (fun g hg => run_fixed _ sh.gates _ g (List.mem_filter.mp hg).1)
    (fix_fits hr _ holds (plant_fits _ _ _))⟩

theorem kept_sound (ok : c.kept n = true) (s u : Env) (h : c.inv.eval s = 1) :
    c.inv.eval (n.step s u) = 1 := by
  simp only [Certificate.kept, Bool.and_eq_true] at ok
  have sh := Certificate.shape_sound ok.1
  obtain ⟨hr, fits⟩ := table_fits sh s u [] (by intro p h; cases h)
  exact implies_sound hr ok.2 (sweep_sound hr fits _) (sweep_sound hr (bank_fits hr _ _ fits) _)
    (by rw [inv_wires sh]; exact h)

theorem entered_sound (ok : c.entered n = true) (s u : Env) (h : c.Starts u) :
    c.inv.eval (n.step s u) = 1 := by
  simp only [Certificate.entered, Bool.and_eq_true] at ok
  have sh := Certificate.shape_sound ok.1
  obtain ⟨hr, fits⟩ := table_fits sh s u c.start (start_wires sh s u h)
  have yes : Rep (row c.bits (wires n s u)) (1 : BitVec 1) [const (ones c.bits) true] := by
    intro k
    cases k with
    | zero => simpa using const_sound hr true
    | succ k => intro t ht; simp at ht
  exact implies_sound hr ok.2 yes (sweep_sound hr (bank_fits hr _ _ fits) _) rfl

theorem shown_sound (ok : c.shown n = true) (s u : Env) (h : c.inv.eval s = 1) :
    c.goal.eval (n.observe s u) = 1 := by
  simp only [Certificate.shown, Bool.and_eq_true] at ok
  have sh := Certificate.shape_sound ok.1
  obtain ⟨hr, fits⟩ := table_fits sh s u [] (by intro p h; cases h)
  exact implies_sound hr ok.2 (sweep_sound hr fits _) (sweep_sound hr (bank_fits hr _ _ fits) _)
    (by rw [inv_wires sh]; exact h)

/-- A reset alone: one start edge gives the condition from any state. -/
theorem once (entered : c.entered n = true) (s u : Env) (h : c.Starts u) :
    c.inv.eval (n.compiledStep s u) = 1 := by
  rw [Netlist.step_correct]
  exact entered_sound entered s u h

/-- From any state that satisfies the invariant, it holds at every cycle. -/
theorem always_from (kept : c.kept n = true) (s : Env) (u : Nat → Env) (h : c.inv.eval s = 1)
    (t : Nat) : c.inv.eval (n.compiledStateAt s u t) = 1 := by
  rw [Netlist.stateAt_correct]
  induction t with
  | zero => exact h
  | succ t ih => exact kept_sound kept _ _ ih

/-- From any state at all, it holds at every cycle after one start edge. -/
theorem always_after (kept : c.kept n = true) (entered : c.entered n = true) (s : Env)
    (u : Nat → Env) (h : c.Starts (u 0)) (t : Nat) :
    c.inv.eval (n.compiledStateAt s u (t+1)) = 1 := by
  rw [Netlist.stateAt_correct]
  induction t with
  | zero => exact entered_sound entered _ _ h
  | succ t ih => exact kept_sound kept _ _ ih

theorem goal_from (kept : c.kept n = true) (shown : c.shown n = true) (s : Env) (u : Nat → Env)
    (h : c.inv.eval s = 1) (t : Nat) :
    c.goal.eval (n.compiledObserve (n.compiledStateAt s u t) (u t)) = 1 := by
  rw [Netlist.observe_correct]
  exact shown_sound shown _ _ (always_from kept s u h t)

theorem goal_after (kept : c.kept n = true) (entered : c.entered n = true) (shown : c.shown n = true)
    (s : Env) (u : Nat → Env) (h : c.Starts (u 0)) (t : Nat) :
    c.goal.eval (n.compiledObserve (n.compiledStateAt s u (t+1)) (u (t+1))) = 1 := by
  rw [Netlist.observe_correct]
  exact shown_sound shown _ _ (always_after kept entered s u h t)

end Meaning
end Verilog2Lean.Sweep
