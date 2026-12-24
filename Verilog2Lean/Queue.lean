import Verilog2Lean.Induct

/-! # First in, first out

A few conditions on two successive samples show that a circuit keeps the order
of its data. `Queue.order` turns them into a statement about every number of
cycles: the words that left, followed by the words still inside, are the words
that were inside at first, followed by the words that entered. -/

namespace Verilog2Lean.Queue
open Circuit Induct

/-- How to read a queue from the wires of a circuit. -/
structure Queue (w c a : Nat) where
  /-- The queue runs in this sample. Otherwise it is empty in the next one. -/
  live : Expr 1
  /-- Number of words inside. -/
  count : Expr c
  /-- In a ring, the cells of the buffer. Otherwise the words themselves, first one first. -/
  cells : List (Expr w)
  ring : Bool
  /-- In a ring, the number of the cell with the first word. -/
  front : Expr a
  /-- A word enters or leaves. -/
  put : Expr 1
  take : Expr 1
  data : Expr w
  /-- Where the leaving word shows, and how many samples later. -/
  out : Expr w
  delay : Nat

variable {w c a : Nat} (q : Queue w c a)

def Queue.cell (i : Nat) : Expr w := q.cells.getD i (.lit 0)

/-- The word j places behind the front. -/
def Queue.word (v : Env) (j : Nat) : BitVec w :=
  (q.cell (if q.ring then ((q.front.eval v).toNat + j) % q.cells.length else j)).eval v

/-- The words inside, front first. -/
def Queue.words (v : Env) : List (BitVec w) :=
  (List.range (q.count.eval v).toNat).map (q.word v)

/-- The words that enter during the first n samples. -/
def Queue.entered (v : Nat → Env) (n : Nat) : List (BitVec w) :=
  (List.range n).flatMap fun i => if q.put.eval (v i) = 1 then [q.data.eval (v i)] else []

/-- The words that leave during the first n samples. -/
def Queue.left (v : Nat → Env) (n : Nat) : List (BitVec w) :=
  (List.range n).flatMap fun i => if q.take.eval (v i) = 1 then [q.out.eval (v (i + q.delay))] else []

/-- An expression about sample f of a window of two. -/
def place (f : Nat) (e : Expr n) : Expr n := e.plug fun _ i => .input (2*i + f)

theorem place_eval {f : Nat} (h : f < 2) (e : Expr n) (v : Nat → Env) :
    (place f e).eval (window 2 v) = e.eval (v f) := by
  rw [place, eval_plug]
  congr 1
  funext w i
  exact window_at h v w i

def implies (a b : Expr 1) : Expr 1 := .bin .or (.inv a) b
def wide (e : Expr n) : Expr (c+a+2) := .zext e
def lit (n : Nat) : Expr (c+a+2) := .lit (BitVec.ofNat _ n)

/-- Cell i keeps its word, unless one enters behind the last. -/
def Queue.keeps (i : Nat) : Fact :=
  .over (implies (place 0 q.live) (.cmp .eq (place 1 (q.cell i)) (.mux
    (.bin .and (place 0 q.put) (.bin .or
      (.cmp .eq (.bin .add (wide (c := c) (a := a) (place 0 q.front)) (wide (place 0 q.count))) (lit i))
      (.cmp .eq (.bin .add (wide (c := c) (a := a) (place 0 q.front)) (wide (place 0 q.count))) (lit (i + q.cells.length)))))
    (place 0 q.data) (place 0 (q.cell i)))))

/-- If the first word is in cell i and leaves, it shows at the output. -/
def Queue.shows (i : Nat) : Fact :=
  .over (implies (place 0 q.live) (implies (place 0 q.take) (implies (.inv (.cmp .eq (place 0 q.count) (.lit 0)))
    (implies (.cmp .eq (wide (c := c) (a := a) (place 0 q.front)) (lit i))
      (.cmp .eq (place q.delay q.out) (place 0 (q.cell i)))))))

/-- Outside a ring, word j comes from this place or the next, or it has just entered. -/
def Queue.follows (j : Nat) : Fact :=
  .over (implies (place 0 q.live) (implies (.cmp .ult (lit (c := c) (a := a) j) (wide (place 1 q.count)))
    (.cmp .eq (place 1 (q.cell j))
      (.mux (.cmp .eq (wide (c := c) (a := a) (place 0 q.count)) (.mux (place 0 q.take) (lit (j+1)) (lit j)))
        (place 0 q.data) (.mux (place 0 q.take) (place 0 (q.cell (j+1))) (place 0 (q.cell j)))))))

/-- What the solver has to show, first for both kinds. A word may pass through an empty
queue. Then it enters and leaves in the same sample. -/
def Queue.laws : List Fact :=
  .at 0 (.cmp .ule (wide (c := c) (a := a) q.count) (lit q.cells.length)) ::
  .over (implies (place 0 q.live) (.cmp .eq
    (.bin .add (wide (c := c) (a := a) (place 1 q.count)) (wide (place 0 q.take)))
    (.bin .add (wide (place 0 q.count)) (wide (place 0 q.put))))) ::
  .over (.bin .or (place 0 q.live) (.cmp .eq (place 1 q.count) (.lit 0))) ::
  .over (implies (place 0 q.live) (implies (place 0 q.take) (implies (.cmp .eq (place 0 q.count) (.lit 0))
    (.cmp .eq (place q.delay q.out) (place 0 q.data))))) ::
  (match q.ring with
  | true =>
    .at 0 (.cmp .ult (wide (c := c) (a := a) q.front) (lit q.cells.length)) ::
    .over (implies (place 0 q.live) (.bin .or
      (.cmp .eq (wide (c := c) (a := a) (place 1 q.front)) (.bin .add (wide (place 0 q.front)) (wide (place 0 q.take))))
      (.cmp .eq (.bin .add (wide (c := c) (a := a) (place 1 q.front)) (lit q.cells.length))
        (.bin .add (wide (place 0 q.front)) (wide (place 0 q.take)))))) ::
    ((List.range q.cells.length).map q.keeps ++ (List.range q.cells.length).map q.shows)
  | false =>
    .over (implies (place 0 q.live) (implies (place 0 q.take) (implies (.inv (.cmp .eq (place 0 q.count) (.lit 0)))
      (.cmp .eq (place q.delay q.out) (place 0 (q.cell 0)))))) ::
    (List.range q.cells.length).map q.follows)

theorem bit (x : BitVec 1) : x = 0 ∨ x = 1 := by
  have : ∀ x : BitVec 1, x = 0 ∨ x = 1 := by decide
  exact this x

theorem implies_eval {a b : Expr 1} {v : Env} : (implies a b).eval v = 1 ↔ (a.eval v = 1 → b.eval v = 1) := by
  simp only [implies, Expr.eval]
  rcases bit (a.eval v) with h | h <;> rcases bit (b.eval v) with g | g <;> rw [h, g] <;> decide

theorem ofBool_one (b : Bool) : BitVec.ofBool b = 1 ↔ b = true := by cases b <;> decide

theorem eq_eval {n : Nat} {a b : Expr n} {v : Env} : (Expr.cmp .eq a b).eval v = 1 ↔ a.eval v = b.eval v := by
  simp only [Expr.eval, Cmp.apply, ofBool_one, beq_iff_eq]

theorem ule_eval {n : Nat} {a b : Expr n} {v : Env} :
    (Expr.cmp .ule a b).eval v = 1 ↔ (a.eval v).toNat ≤ (b.eval v).toNat := by
  simp only [Expr.eval, Cmp.apply, ofBool_one, BitVec.ule, decide_eq_true_eq]

theorem ult_eval {n : Nat} {a b : Expr n} {v : Env} :
    (Expr.cmp .ult a b).eval v = 1 ↔ (a.eval v).toNat < (b.eval v).toNat := by
  simp only [Expr.eval, Cmp.apply, ofBool_one, BitVec.ult, decide_eq_true_eq]

theorem shift_words {α : Type} {f g : Nat → α} {l m a b : Nat} {d : α} (size : m + a = l + b) (_ : a ≤ 1) (hb : b ≤ 1)
    (cell : ∀ j, j < m → g j = if l = j + a then d else f (j + a)) :
    (List.range m).map g = ((List.range l).map f ++ (if b = 1 then [d] else [])).drop a := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_drop, List.getElem?_append]
  simp only [List.getElem?_map, List.length_map, List.length_range]
  by_cases h : j < m
  · rw [List.getElem?_range h, Option.map_some, cell j h]
    by_cases e : l = j + a
    · have : b = 1 := by omega
      rw [ite_eq_left e, ite_eq_right (by omega), ite_eq_left this, show a + j - l = 0 by omega]; rfl
    · rw [ite_eq_right e, ite_eq_left (by omega), List.getElem?_range (by omega), Nat.add_comm a j]; rfl
  · rw [List.getElem?_eq_none (by simpa using h), ite_eq_right (by omega)]
    by_cases k : b = 1
    · rw [ite_eq_left k, List.getElem?_eq_none (by simp; omega)]; rfl
    · rw [ite_eq_right k]; rfl

/-- The words inside and a word that enters in this sample. -/
def Queue.offered (v : Env) : List (BitVec w) :=
  q.words v ++ (if q.put.eval v = 1 then [q.data.eval v] else [])

/-- What the laws say about the two samples from i on. -/
structure Queue.Step (v : Nat → Env) (i : Nat) : Prop where
  words : q.live.eval (v i) = 1 → q.words (v (i+1)) = (q.offered (v i)).drop (q.take.eval (v i)).toNat
  front : q.live.eval (v i) = 1 → q.take.eval (v i) = 1 →
    q.offered (v i) = q.out.eval (v (i + q.delay)) :: (q.offered (v i)).drop 1
  empty : q.live.eval (v i) ≠ 1 → q.words (v (i+1)) = []

theorem small_bit (x : BitVec 1) : x.toNat ≤ 1 := by have := x.isLt; omega

theorem wrap {x n : Nat} (h : x < 2*n) : x % n = if x < n then x else x - n := by
  split
  · exact Nat.mod_eq_of_lt ‹_›
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem or_one {x y : BitVec 1} : (x ||| y) = 1 ↔ x = 1 ∨ y = 1 := by
  rcases bit x with h | h <;> rcases bit y with g | g <;> rw [h, g] <;> decide

theorem and_one {x y : BitVec 1} : (x &&& y) = 1 ↔ x = 1 ∧ y = 1 := by
  rcases bit x with h | h <;> rcases bit y with g | g <;> rw [h, g] <;> decide

theorem toNat_wide {n m : Nat} (h : n ≤ m) (x : BitVec n) : (x.zeroExtend m).toNat = x.toNat := by
  rw [BitVec.zeroExtend, BitVec.toNat_setWidth]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) h))

theorem Queue.step (delay : q.delay < 2) (size : 2 * q.cells.length < 2^(c+a+2)) {v : Nat → Env}
    (h : ∀ f ∈ q.laws, f.Holds 2 v) (h' : (q.laws.head (by simp [Queue.laws])).Holds 2 fun f => v (1+f)) : q.Step v 0 := by
  simp only [Queue.laws, List.forall_mem_cons] at h
  obtain ⟨h0, h2, h3, hp, h⟩ := h
  have two : (0 : Nat) < 2 := by decide
  have one : (1 : Nat) < 2 := by decide
  have cl : ∀ x : BitVec c, (x.zeroExtend (c+a+2)).toNat = x.toNat := toNat_wide (by omega)
  have al : ∀ x : BitVec a, (x.zeroExtend (c+a+2)).toNat = x.toNat := toNat_wide (by omega)
  have bl : ∀ x : BitVec 1, (x.zeroExtend (c+a+2)).toNat = x.toNat := toNat_wide (by omega)
  have bc : 4 * 2^c ≤ 2^(c+a+2) := by
    rw [show 4 * 2^c = 2^(c+2) by rw [Nat.pow_add]; omega]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have ba : 4 * 2^a ≤ 2^(c+a+2) := by
    rw [show 4 * 2^a = 2^(a+2) by rw [Nat.pow_add]; omega]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have low := (q.count.eval (v 0)).isLt
  have low' := (q.count.eval (v 1)).isLt
  have lof := (q.front.eval (v 0)).isLt
  have lof' := (q.front.eval (v 1)).isLt
  have pc : 0 < 2^c := Nat.two_pow_pos c
  have pa : 0 < 2^a := Nat.two_pow_pos a
  have number : ∀ n, n < 2^(c+a+2) → (BitVec.ofNat (c+a+2) n).toNat = n := fun n hn => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
  have bt := small_bit (q.take.eval (v 0))
  have bp := small_bit (q.put.eval (v 0))
  have top0 : (q.count.eval (v 0)).toNat ≤ q.cells.length := by
    have := ule_eval.mp (show (Expr.cmp .ule _ _).eval (v 0) = 1 from h0)
    simp only [Expr.eval, wide, lit] at this
    rwa [cl, number _ (by omega)] at this
  have top : (q.count.eval (v 1)).toNat ≤ q.cells.length := by
    have := ule_eval.mp (show (Expr.cmp .ule _ _).eval (v 1) = 1 from h')
    simp only [Expr.eval, wide, lit] at this
    rwa [cl, number _ (by omega)] at this
  have sum : q.live.eval (v 0) = 1 → (q.count.eval (v 1)).toNat + (q.take.eval (v 0)).toNat =
      (q.count.eval (v 0)).toNat + (q.put.eval (v 0)).toNat := by
    intro live
    have := implies_eval.mp h2 (by rw [place_eval two]; exact live)
    have := congrArg BitVec.toNat (eq_eval.mp this)
    simp only [Expr.eval, wide, Binary.apply, place_eval two, place_eval one] at this
    rwa [BitVec.toNat_add, BitVec.toNat_add, cl, cl, bl, bl, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have e0 : q.count.eval (v 0) = 0 ↔ (q.count.eval (v 0)).toNat = 0 := by
    rw [← BitVec.toNat_inj]; simp
  have pt : q.put.eval (v 0) = 1 ↔ (q.put.eval (v 0)).toNat = 1 := by rw [← BitVec.toNat_inj]; rfl
  have some_ : ∀ {e : Expr 1}, (implies (.inv (.cmp .eq (place 0 q.count) (.lit 0))) e).eval (window 2 v) = 1 →
      (q.count.eval (v 0)).toNat ≠ 0 → e.eval (window 2 v) = 1 := by
    intro e he ne
    refine implies_eval.mp he ?_
    have : ¬ (Expr.cmp .eq (place 0 q.count) (.lit 0)).eval (window 2 v) = 1 := by
      rw [eq_eval, place_eval two]; exact fun z => ne (e0.mp z)
    have := (bit _).resolve_right this
    simp only [Expr.eval] at this ⊢
    rw [this]; decide
  -- The two kinds differ in how a word is found.
  have both : q.live.eval (v 0) = 1 →
      (∀ j, j < (q.count.eval (v 1)).toNat → q.word (v 1) j =
        if (q.count.eval (v 0)).toNat = j + (q.take.eval (v 0)).toNat then q.data.eval (v 0)
        else q.word (v 0) (j + (q.take.eval (v 0)).toNat)) ∧
      (q.take.eval (v 0) = 1 → (q.count.eval (v 0)).toNat ≠ 0 → q.word (v 0) 0 = q.out.eval (v (0 + q.delay))) := by
    intro live
    cases kind : q.ring with
    | true =>
      simp only [kind, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, List.mem_range] at h
      obtain ⟨hf, h6, h5, h4⟩ := h
      have front : (q.front.eval (v 0)).toNat < q.cells.length := by
        have := ult_eval.mp (show (Expr.cmp .ult _ _).eval (v 0) = 1 from hf)
        simp only [Expr.eval, wide, lit] at this
        rwa [al, number _ (by omega)] at this
      have moves : q.live.eval (v 0) = 1 →
          (q.front.eval (v 1)).toNat = (q.front.eval (v 0)).toNat + (q.take.eval (v 0)).toNat ∨
          (q.front.eval (v 1)).toNat + q.cells.length = (q.front.eval (v 0)).toNat + (q.take.eval (v 0)).toNat := by
        intro live
        have := or_one.mp (implies_eval.mp h6 (by rw [place_eval two]; exact live))
        rcases this with this | this
        · have := congrArg BitVec.toNat (eq_eval.mp this)
          simp only [Expr.eval, wide, Binary.apply, place_eval two, place_eval one] at this
          rw [BitVec.toNat_add, al, al, bl, Nat.mod_eq_of_lt (by omega)] at this
          exact .inl this
        · have := congrArg BitVec.toNat (eq_eval.mp this)
          simp only [Expr.eval, wide, lit, Binary.apply, place_eval two, place_eval one] at this
          rw [BitVec.toNat_add, BitVec.toNat_add, al, al, bl, number _ (by omega), Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)] at this
          exact .inr this
      have keeps : q.live.eval (v 0) = 1 → ∀ i, i < q.cells.length → (q.cell i).eval (v 1) =
          if q.put.eval (v 0) = 1 ∧ ((q.front.eval (v 0)).toNat + (q.count.eval (v 0)).toNat = i ∨
            (q.front.eval (v 0)).toNat + (q.count.eval (v 0)).toNat = i + q.cells.length)
          then q.data.eval (v 0) else (q.cell i).eval (v 0) := by
        intro live i hi
        have := eq_eval.mp (implies_eval.mp (h5 i hi) (by rw [place_eval two]; exact live))
        rw [place_eval one] at this
        rw [this]
        have e : ∀ n, n < 2^(c+a+2) → (((q.front.eval (v 0)).zeroExtend (c+a+2) + (q.count.eval (v 0)).zeroExtend (c+a+2) =
            BitVec.ofNat (c+a+2) n) ↔ (q.front.eval (v 0)).toNat + (q.count.eval (v 0)).toNat = n) := by
          intro n hn
          rw [← BitVec.toNat_inj, BitVec.toNat_add, al, cl, number _ hn, Nat.mod_eq_of_lt (by omega)]
        simp only [Expr.eval, Cmp.apply, Binary.apply, ofBool_one, beq_iff_eq, and_one, or_one, wide, lit, place_eval two,
          e i (by omega), e (i + q.cells.length) (by omega)]
      have sum := sum live
      have moves := moves live
      constructor
      · intro j hj
        have at_ : ((q.front.eval (v 1)).toNat + j) % q.cells.length =
            ((q.front.eval (v 0)).toNat + (j + (q.take.eval (v 0)).toNat)) % q.cells.length := by
          rcases moves with m | m
          · congr 1; omega
          · rw [← Nat.add_mod_right ((q.front.eval (v 1)).toNat + j)]; congr 1; omega
        have w := wrap (n := q.cells.length) (x := (q.front.eval (v 0)).toNat + (j + (q.take.eval (v 0)).toNat)) (by omega)
        have lt := Nat.mod_lt ((q.front.eval (v 0)).toNat + (j + (q.take.eval (v 0)).toNat)) (show 0 < q.cells.length by omega)
        simp only [Queue.word, kind, ite_true]
        rw [at_, keeps live _ lt]
        generalize ((q.front.eval (v 0)).toNat + (j + (q.take.eval (v 0)).toNat)) % q.cells.length = i at w lt
        by_cases full : (q.count.eval (v 0)).toNat = j + (q.take.eval (v 0)).toNat
        · rw [ite_eq_left full, ite_eq_left]
          refine ⟨pt.mpr (by omega), ?_⟩
          split at w <;> omega
        · rw [ite_eq_right full, ite_eq_right]
          rintro ⟨p, e⟩
          have p := pt.mp p
          split at w <;> omega
      · intro take ne
        have shown := some_ (implies_eval.mp (implies_eval.mp (h4 _ front) (by rw [place_eval two]; exact live))
          (by rw [place_eval two]; exact take)) ne
        have shown := eq_eval.mp (implies_eval.mp shown (eq_eval.mpr (by
          simp only [wide, lit, Expr.eval, place_eval two]
          exact BitVec.eq_of_toNat_eq (by rw [al, number _ (by omega)]))))
        rw [place_eval two, place_eval delay] at shown
        simp only [Queue.word, kind, ite_true, Nat.zero_add, Nat.add_zero]
        rw [shown, Nat.mod_eq_of_lt front]
    | false =>
      simp only [kind, List.forall_mem_cons, List.forall_mem_map, List.mem_range] at h
      obtain ⟨h4, h5⟩ := h
      have sum := sum live
      constructor
      · intro j hj
        have := implies_eval.mp (implies_eval.mp (h5 j (by omega)) (by rw [place_eval two]; exact live)) (by
          refine ult_eval.mpr ?_
          simp only [Expr.eval, wide, lit, place_eval one]
          rw [cl, number _ (by omega)]
          exact hj)
        have := eq_eval.mp this
        rw [place_eval one] at this
        have e : ∀ n, n ≤ q.cells.length → (((q.count.eval (v 0)).zeroExtend (c+a+2) = BitVec.ofNat (c+a+2) n) ↔
            (q.count.eval (v 0)).toNat = n) := by
          intro n hn
          rw [← BitVec.toNat_inj, cl, number _ (by omega)]
        have e0 := e j (by omega)
        have e1 := e (j+1) (by omega)
        have ne : (0 : BitVec 1) ≠ 1 := by decide
        have z : (0 : BitVec 1).toNat = 0 := rfl
        have o : (1 : BitVec 1).toNat = 1 := rfl
        simp only [Queue.word, kind]
        simp only [Bool.false_eq_true, ite_false]
        rw [this]
        rcases bit (q.take.eval (v 0)) with t | t
        · simp only [Expr.eval, Cmp.apply, ofBool_one, beq_iff_eq, wide, lit, place_eval two, t, z, ne, ite_false, Nat.add_zero, e0]
        · simp only [Expr.eval, Cmp.apply, ofBool_one, beq_iff_eq, wide, lit, place_eval two, t, o, ite_true, e1]
      · intro take ne
        have shown := eq_eval.mp (some_ (implies_eval.mp (implies_eval.mp h4 (by rw [place_eval two]; exact live))
          (by rw [place_eval two]; exact take)) ne)
        rw [place_eval two, place_eval delay] at shown
        simp only [Queue.word, kind]
        simp only [Bool.false_eq_true, ite_false, Nat.zero_add]
        exact shown.symm
  constructor
  · intro live
    have r := shift_words (f := q.word (v 0)) (g := q.word (v 1)) (sum live) (small_bit _) (small_bit _) (both live).1
    simp only [← pt] at r
    exact r
  · intro live take
    rw [Queue.offered, Queue.words]
    cases hm : (q.count.eval (v 0)).toNat with
    | zero =>
      have sum := sum live
      have o : (1 : BitVec 1).toNat = 1 := rfl
      rw [take, o, hm] at sum
      have p : q.put.eval (v 0) = 1 := pt.mpr (by omega)
      have shown := implies_eval.mp (implies_eval.mp (implies_eval.mp hp (by rw [place_eval two]; exact live))
        (by rw [place_eval two]; exact take)) (eq_eval.mpr (by rw [place_eval two]; exact e0.mpr hm))
      have shown := eq_eval.mp shown
      rw [place_eval two, place_eval delay] at shown
      rw [ite_eq_left p, Nat.zero_add, shown]; rfl
    | succ m =>
      rw [← (both live).2 take (by omega), List.range_succ_eq_map]
      rfl
  · intro dead
    have zero : q.live.eval (v 0) = 0 := (bit _).resolve_right dead
    have r := (or_one.mp h3).resolve_left (by rw [place_eval two, zero]; decide)
    have := eq_eval.mp r
    rw [place_eval one] at this
    rw [Queue.words, Nat.zero_add, show q.count.eval (v 1) = 0 from this]; simp

/-- Nothing is lost, repeated or reordered while the queue runs. -/
theorem Queue.order {v : Nat → Env} (n : Nat) (step : ∀ i, i < n → q.Step v i)
    (live : ∀ i, i < n → q.live.eval (v i) = 1) :
    q.left v n ++ q.words (v n) = q.words (v 0) ++ q.entered v n := by
  induction n with
  | zero => simp [Queue.left, Queue.entered]
  | succ n ih =>
    have ih := ih (fun i h => step i (by omega)) (fun i h => live i (by omega))
    have s := step n (by omega)
    have l := live n (by omega)
    have front : (if q.take.eval (v n) = 1 then [q.out.eval (v (n + q.delay))] else []) ++
        (q.offered (v n)).drop (q.take.eval (v n)).toNat = q.offered (v n) := by
      rcases bit (q.take.eval (v n)) with t | t
      · rw [t]; rfl
      · rw [ite_eq_left t, t]; exact (s.front l t).symm
    have a : q.left v (n+1) = q.left v n ++ (if q.take.eval (v n) = 1 then [q.out.eval (v (n + q.delay))] else []) := by
      simp [Queue.left, List.range_succ]
    have b : q.entered v (n+1) = q.entered v n ++ (if q.put.eval (v n) = 1 then [q.data.eval (v n)] else []) := by
      simp [Queue.entered, List.range_succ]
    rw [a, b, s.words l, List.append_assoc, front, Queue.offered, ← List.append_assoc, ih, List.append_assoc]

section
variable {n : Netlist}

/-- The laws at every cycle give the step at every cycle. -/
theorem Queue.steps (delay : q.delay < 2) (size : 2 * q.cells.length < 2^(c+a+2)) {first : Nat} (s : Env)
    (u : Nat → Env) (h : ∀ t, first ≤ t → ∀ f ∈ q.laws, f.Holds 2 (from_ n s u t)) (t : Nat) (late : first ≤ t) (i : Nat) :
    q.Step (from_ n s u t) i := by
  have r := q.step delay size (h (t+i) (by omega)) (by
    have := h (t+i+1) (by omega) _ (List.head_mem (l := q.laws) (by simp [Queue.laws]))
    have e : (fun f => from_ n s u (t+i) (1+f)) = from_ n s u (t+i+1) := by
      funext f; simp only [from_]; congr 1; omega
    rwa [e])
  have e : ∀ f, from_ n s u (t+i) f = from_ n s u t (i+f) := by
    intro f; simp only [from_]; congr 1; omega
  constructor
  · have := r.words; simp only [e, Nat.add_zero, Nat.zero_add] at this; exact this
  · have := r.front; simp only [e, Nat.add_zero, Nat.zero_add] at this; exact this
  · have := r.empty; simp only [e, Nat.add_zero, Nat.zero_add] at this; exact this

/-- While the queue runs, the words that left and those still inside are the words
that were inside at first and those that entered, in the same order. -/
theorem Queue.sound (delay : q.delay < 2) (size : 2 * q.cells.length < 2^(c+a+2)) {first : Nat} (s : Env)
    (u : Nat → Env) (h : ∀ t, first ≤ t → ∀ f ∈ q.laws, f.Holds 2 (from_ n s u t)) (t : Nat) (late : first ≤ t)
    (k : Nat) (live : ∀ i, i < k → q.live.eval (trace n s u (t+i)) = 1) :
    q.left (from_ n s u t) k ++ q.words (trace n s u (t+k)) =
      q.words (trace n s u t) ++ q.entered (from_ n s u t) k :=
  q.order k (fun i _ => q.steps delay size s u h t late i) live

/-- After any sample in which the queue does not run, usually a reset, it starts empty. -/
theorem Queue.fresh (delay : q.delay < 2) (size : 2 * q.cells.length < 2^(c+a+2)) {first : Nat} (s : Env)
    (u : Nat → Env) (h : ∀ t, first ≤ t → ∀ f ∈ q.laws, f.Holds 2 (from_ n s u t)) (t : Nat) (late : first ≤ t)
    (stopped : q.live.eval (trace n s u t) ≠ 1)
    (k : Nat) (live : ∀ i, i < k → q.live.eval (trace n s u (t+1+i)) = 1) :
    q.left (from_ n s u (t+1)) k ++ q.words (trace n s u (t+1+k)) = q.entered (from_ n s u (t+1)) k := by
  have r := q.sound delay size s u h (t+1) (by omega) k live
  have e := (q.steps delay size s u h t late 0).empty stopped
  simp only [from_, Nat.zero_add] at e
  rwa [e, List.nil_append] at r
end

end Verilog2Lean.Queue
