/-!
Refutation of clause sets, checked by reverse unit propagation.

A literal is a natural number: `2*v` for variable v and `2*v+1` for its
negation. Variable 32 is always false, so 64 and 65 are the constants. For
propagation, a clause is a bit mask over literals, and so is the set of
literals known to be false. A proof lists the variables that it uses, and the
masks number only those, which keeps them short.
No literal is below 64. The low bits of the set of false literals hold a serial
number: Lean hashes a natural number by its low 64 bits, and equal hashes for
all sets would slow every lookup in the kernel's caches. One propagation step is a few operations on natural numbers. Lean's kernel
computes these directly, which makes solver proofs with many steps practical
without native evaluation or a further axiom.

The functions here are written for that kernel. They use recursors and the
accelerated operations of `Nat`, pass results on to a continuation, and force
each number as soon as it exists, so no unevaluated term can grow.
-/
namespace Verilog2Lean.Refute

/-! ## Kernel idioms -/

/-- Choice by a Boolean. -/
noncomputable def test (b t e : Bool) : Bool := @Bool.rec (fun _ => Bool) e t b
/-- Continue with a number after its evaluation. -/
noncomputable def force (n : Nat) (k : Nat → Bool) : Bool :=
  @Nat.rec (fun _ => Bool) (k 0) (fun m _ => k (Nat.succ m)) n
/-- The first field of a stream, and the rest. -/
noncomputable def read (w n : Nat) (k : Nat → Nat → Bool) : Bool :=
  force (Nat.land n (Nat.pred (Nat.shiftLeft 1 w))) fun x => force (Nat.shiftRight n w) fun n => k x n

theorem test_eq (b t e : Bool) : test b t e = if b = true then t else e := by cases b <;> rfl
theorem force_eq (n : Nat) (k : Nat → Bool) : force n k = k n := by cases n <;> rfl
theorem read_eq (w n : Nat) (k : Nat → Nat → Bool) :
    read w n k = k (Nat.land n (Nat.pred (Nat.shiftLeft 1 w))) (Nat.shiftRight n w) := by
  rw [read, force_eq, force_eq]

theorem land_eq (a b : Nat) : Nat.land a b = a &&& b := rfl
theorem lor_eq (a b : Nat) : Nat.lor a b = a ||| b := rfl
theorem xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
theorem shl_eq (a b : Nat) : Nat.shiftLeft a b = a <<< b := rfl
theorem shr_eq (a b : Nat) : Nat.shiftRight a b = a >>> b := rfl
theorem beq_iff (a b : Nat) : Nat.beq a b = true ↔ a = b := by rw [Nat.beq_eq]
theorem ble_iff (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := by rw [Nat.ble_eq]

/-! ## Literals and clauses -/

abbrev Valuation := Nat → Bool

def lit (v : Valuation) (l : Nat) : Bool := v (l / 2) ^^ decide (l % 2 = 1)

/-- Some literal in the mask is true. -/
def Holds (v : Valuation) (m : Nat) : Prop := ∃ l, 64 ≤ l ∧ m.testBit l = true ∧ lit v l = true

def mask : List Nat → Nat
  | [] => 0
  | l :: ls => 1 <<< l ||| mask ls

theorem one_shiftLeft_testBit (l k : Nat) : (1 <<< l).testBit k = decide (k = l) := by
  rw [Nat.testBit_shiftLeft]
  by_cases h : k = l
  · subst h; simp
  · by_cases g : k ≥ l
    · obtain ⟨m, e⟩ : ∃ m, k - l = m + 1 := ⟨k - l - 1, by omega⟩
      rw [e, Nat.testBit_succ]; simp [h]
    · simp [g, h]

theorem mask_testBit (ls : List Nat) (k : Nat) : (mask ls).testBit k = decide (k ∈ ls) := by
  induction ls with
  | nil => simp [mask]
  | cons l ls ih =>
    rw [mask, Nat.testBit_or, ih, one_shiftLeft_testBit]
    simp [List.mem_cons]

def flip (l : Nat) : Nat := l ^^^ 1

theorem lit_flip (v : Valuation) (l : Nat) : lit v (flip l) = !(lit v l) := by
  have a : (l ^^^ 1) / 2 = l / 2 := by rw [Nat.xor_div_two]; simp
  have b : (l ^^^ 1) % 2 = (l + 1) % 2 := by
    have := @Nat.xor_mod_two_eq_one l 1
    omega
  unfold lit flip
  rw [a, b]
  rcases Nat.mod_two_eq_zero_or_one l with h | h
  · have : (l + 1) % 2 = 1 := by omega
    rw [this, h]; simp
  · have : (l + 1) % 2 = 0 := by omega
    rw [this, h]; simp

/-- A clause as its literals. -/
inductive Clause where
  | one (a : Nat)
  | two (a b : Nat)
  | tri (a b c : Nat)
  /-- Some literal in a mask. -/
  | any (as : List Nat)

/-- A literal with a known value. -/
def Is (v : Valuation) (l : Nat) (b : Bool) : Prop := 64 ≤ l ∧ lit v l = b

theorem flip_ge {a : Nat} (h : 64 ≤ a) : 64 ≤ Nat.xor a 1 := by
  have : (a ^^^ 1) / 2 = a / 2 := by rw [Nat.xor_div_two]; simp
  rw [xor_eq]; omega

theorem Is.flip {v : Valuation} {a : Nat} {x : Bool} (h : Is v a x) : Is v (Nat.xor a 1) (!x) :=
  ⟨flip_ge h.1, by rw [← h.2]; exact lit_flip v a⟩

/-- Some literal of the clause is true. -/
def Clause.Holds (v : Valuation) : Clause → Prop
  | .one a => Is v a true
  | .two a b => Is v a true ∨ Is v b true
  | .tri a b c => Is v a true ∨ Is v b true ∨ Is v c true
  | .any as => ∃ a ∈ as, Is v a true

/-! ## Short numbers for the variables in use -/

/-- Positions of numbers. Keys direct the search, but only the leaves count. -/
inductive Index where
  | leaf (x i : Nat)
  | node (key : Nat) (l r : Index)

/-- The position of x, or none by the value 0. Positions start from 1. -/
noncomputable def Index.seek (t : Index) (x : Nat) : Nat :=
  @Index.rec (fun _ => Nat) (fun y i => @Bool.rec (fun _ => Nat) 0 i (Nat.beq y x))
    (fun key _ _ l r => @Bool.rec (fun _ => Nat) l r (Nat.ble key x)) t

/-- Index a list of increasing numbers. Passes on the first number and the rest of the list. -/
noncomputable def index : Nat → Nat → List Nat → (Index → Nat → List Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → List Nat → (Index → Nat → List Nat → Bool) → Bool)
    (fun i xs k => @List.rec Nat (fun _ => Bool) false (fun x xs _ => force x fun x => k (.leaf x i) x xs) xs)
    (fun d ih i xs k => ih i xs fun l low xs =>
      @List.rec Nat (fun _ => Bool) (k l low []) (fun _ _ _ =>
        force (Nat.add i (Nat.pow 2 d)) fun j => ih j xs fun r high xs => k (.node high l r) low xs) xs)

/-- Every leaf tells the position of its number. -/
def Index.Right (xs : List Nat) : Index → Prop
  | .leaf x i => 0 < i ∧ xs[i-1]? = some x
  | .node _ l r => l.Right xs ∧ r.Right xs

theorem Index.seek_right {xs : List Nat} {t : Index} (h : t.Right xs) (x : Nat) :
    t.seek x = 0 ∨ (0 < t.seek x ∧ xs[t.seek x - 1]? = some x) := by
  induction t with
  | leaf y i =>
    change @Bool.rec (fun _ => Nat) 0 i (Nat.beq y x) = 0 ∨ (0 < @Bool.rec (fun _ => Nat) 0 i (Nat.beq y x) ∧
      xs[@Bool.rec (fun _ => Nat) 0 i (Nat.beq y x) - 1]? = some x)
    cases e : Nat.beq y x with
    | false => exact .inl rfl
    | true => have := (beq_iff _ _).mp e; subst this; exact .inr h
  | node key l r hl hr =>
    change @Bool.rec (fun _ => Nat) (l.seek x) (r.seek x) (Nat.ble key x) = 0 ∨
      (0 < @Bool.rec (fun _ => Nat) (l.seek x) (r.seek x) (Nat.ble key x) ∧
      xs[@Bool.rec (fun _ => Nat) (l.seek x) (r.seek x) (Nat.ble key x) - 1]? = some x)
    cases Nat.ble key x with
    | false => exact hl h.1
    | true => exact hr h.2

/-- If no right index satisfies the continuation, the check fails. -/
theorem index_any (all : List Nat) (d i : Nat) (xs : List Nat) (k : Index → Nat → List Nat → Bool)
    (at_ : ∀ j, xs[j]? = all[i - 1 + j]?) (pos : 0 < i) (len : i - 1 + xs.length = all.length)
    (h : ∀ t low rest, t.Right all → (∀ j, rest[j]? = all[i + 2 ^ d - 1 + j]? ∨ rest = []) →
      (rest ≠ [] → i + 2 ^ d - 1 + rest.length = all.length) → k t low rest = false) :
    index d i xs k = false := by
  induction d generalizing i xs k with
  | zero =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      change force x (fun x => k (.leaf x i) x xs) = false
      rw [force_eq]
      apply h
      · exact ⟨pos, by have := at_ 0; simpa using this.symm⟩
      · intro j; left
        have := at_ (j+1)
        rw [List.getElem?_cons_succ] at this
        rw [this]; congr 1; omega
      · intro _; rw [List.length_cons] at len; omega
  | succ d ih =>
    have p : 2 ^ (d+1) = 2 ^ d + 2 ^ d := by omega
    change index d i xs (fun l low xs => @List.rec Nat (fun _ => Bool) (k l low []) (fun _ _ _ =>
      force (Nat.add i (Nat.pow 2 d)) fun j => index d j xs fun r high xs => k (.node high l r) low xs) xs) = false
    apply ih i xs _ at_ pos len
    intro l low rest hl hr hn
    cases rest with
    | nil => exact h _ _ _ hl (fun _ => .inr rfl) (fun e => absurd rfl e)
    | cons y ys =>
      change force (i + 2 ^ d) (fun j => index d j (y :: ys) fun r high xs => k (.node high l r) low xs) = false
      rw [force_eq]
      have at' : ∀ j, (y :: ys)[j]? = all[i + 2 ^ d - 1 + j]? := by
        intro j
        rcases hr j with e | e
        · exact e
        · cases e
      have pos' : 0 < i + 2 ^ d := Nat.lt_of_lt_of_le pos (Nat.le_add_right _ _)
      have len' := hn (by simp)
      apply ih (i + 2 ^ d) (y :: ys) _ at' <;> try assumption
      · intro r high rest hr' ha hb
        have e : i + 2 ^ (d+1) = i + 2 ^ d + 2 ^ d := by omega
        rw [e] at h
        exact h _ _ _ ⟨hl, hr'⟩ ha hb

/-- The short form of a literal. One without a number becomes true. -/
noncomputable def short (t : Index) (l : Nat) : Nat :=
  @Bool.rec (fun _ => Nat)
    ((fun i => @Nat.rec (fun _ => Nat) 65 (fun _ _ => Nat.add (Nat.mul 2 (Nat.add i 32)) (Nat.land l 1)) i)
      (t.seek (Nat.shiftRight l 1))) l (Nat.ble l 65)

/-- The valuation of the short numbers. -/
def behind (xs : List Nat) (v : Valuation) : Valuation := fun j =>
  if j ≤ 32 then false else match xs[j - 33]? with | some x => v x | none => false

theorem short_true {xs : List Nat} {t : Index} (h : t.Right xs) {v : Valuation} (zero : v 32 = false) {l : Nat}
    (yes : Is v l true) : Is (behind xs v) (short t l) true := by
  have one : lit (behind xs v) 65 = true := by simp [lit, behind]
  unfold short
  cases e : Nat.ble l 65 with
  | true =>
    have low := (ble_iff _ _).mp e
    have := yes.1
    rcases (by omega : l = 64 ∨ l = 65) with g | g
    · subst g; have := yes.2; simp [lit, zero] at this
    · subst g; exact ⟨by omega, one⟩
  | false =>
    dsimp only
    rcases Index.seek_right h (Nat.shiftRight l 1) with g | ⟨pos, g⟩
    · rw [g]; exact ⟨(by change 64 ≤ 65; omega), one⟩
    · generalize t.seek (Nat.shiftRight l 1) = i at pos g
      cases i with
      | zero => omega
      | succ i =>
        change Is (behind xs v) (2 * (i + 1 + 32) + (l &&& 1)) true
        have half : Nat.shiftRight l 1 = l / 2 := by rw [shr_eq, Nat.shiftRight_eq_div_pow]
        rw [half, Nat.add_sub_cancel] at g
        rw [Nat.and_one_is_mod]
        have a : (2 * (i + 1 + 32) + l % 2) / 2 = i + 33 := by omega
        have b : (2 * (i + 1 + 32) + l % 2) % 2 = l % 2 := by omega
        refine ⟨by omega, ?_⟩
        have c : behind xs v (i + 33) = v (l / 2) := by
          rw [behind, ite_eq_right (by omega), Nat.add_sub_cancel, g]
        rw [lit, a, b, c]; exact yes.2

/-- The mask of a clause in short numbers. -/
noncomputable def Clause.mask (t : Index) (c : Clause) : Nat :=
  @Clause.rec (fun _ => Nat) (fun a => Nat.shiftLeft 1 (short t a))
    (fun a b => Nat.lor (Nat.shiftLeft 1 (short t a)) (Nat.shiftLeft 1 (short t b)))
    (fun a b c => Nat.lor (Nat.shiftLeft 1 (short t a)) (Nat.lor (Nat.shiftLeft 1 (short t b)) (Nat.shiftLeft 1 (short t c))))
    (fun as => @List.rec Nat (fun _ => Nat) 0 (fun a _ ih => Nat.lor (Nat.shiftLeft 1 (short t a)) ih) as) c

theorem bit_holds {v : Valuation} {l : Nat} (h : Is v l true) : Holds v (Nat.shiftLeft 1 l) :=
  ⟨l, h.1, by rw [shl_eq, one_shiftLeft_testBit]; simp, h.2⟩
theorem Holds.left {v : Valuation} {a b : Nat} (h : Holds v a) : Holds v (Nat.lor a b) := by
  obtain ⟨l, g, m, t⟩ := h; exact ⟨l, g, by rw [lor_eq, Nat.testBit_or, m]; rfl, t⟩
theorem Holds.right {v : Valuation} {a b : Nat} (h : Holds v b) : Holds v (Nat.lor a b) := by
  obtain ⟨l, g, m, t⟩ := h; exact ⟨l, g, by rw [lor_eq, Nat.testBit_or, m, Bool.or_true], t⟩

theorem Clause.mask_holds {xs : List Nat} {t : Index} (h : t.Right xs) {v : Valuation} (zero : v 32 = false)
    {c : Clause} (yes : c.Holds v) : Refute.Holds (behind xs v) (c.mask t) := by
  cases c with
  | one a => exact bit_holds (short_true h zero yes)
  | two a b => rcases yes with y | y
               · exact (bit_holds (short_true h zero y)).left
               · exact (bit_holds (short_true h zero y)).right
  | tri a b c => rcases yes with y | y | y
                 · exact (bit_holds (short_true h zero y)).left
                 · exact (bit_holds (short_true h zero y)).left.right
                 · exact (bit_holds (short_true h zero y)).right.right
  | any as =>
    obtain ⟨a, m, y⟩ := yes
    induction as with
    | nil => cases m
    | cons b bs ih =>
      rcases List.mem_cons.mp m with e | e
      · subst e; exact (bit_holds (short_true h zero y)).left
      · exact Refute.Holds.right (ih e)

/-! ## Clause storage -/

/-- Clauses from key on are in the right subtree. -/
inductive Tree where
  | leaf (m : Nat)
  | node (key : Nat) (l r : Tree)

noncomputable def Tree.get (t : Tree) (i : Nat) : Nat :=
  @Tree.rec (fun _ => Nat) (fun m => m) (fun key _ _ l r => @Bool.rec (fun _ => Nat) l r (Nat.ble key i)) t

theorem Tree.get_leaf (m i : Nat) : (Tree.leaf m).get i = m := rfl
theorem Tree.get_node (key : Nat) (l r : Tree) (i : Nat) :
    (Tree.node key l r).get i = if key ≤ i then r.get i else l.get i := by
  change @Bool.rec (fun _ => Nat) (l.get i) (r.get i) (Nat.ble key i) = _
  cases h : Nat.ble key i
  · rw [ite_eq_right]; intro g; rw [Nat.ble_eq.mpr g] at h; cases h
  · rw [ite_eq_left (Nat.ble_eq.mp h)]

/-- Fill a tree of depth d, whose first clause has number o. The value for an
absent clause is never used. -/
noncomputable def build : Nat → Nat → List Nat → (Tree → List Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → List Nat → (Tree → List Nat → Bool) → Bool)
    (fun _ cs k => @List.rec Nat (fun _ => Bool) (k (.leaf 2) []) (fun c cs _ => k (.leaf c) cs) cs)
    (fun d ih o cs k => force (Nat.add o (Nat.pow 2 d)) fun key =>
      ih o cs fun l cs => ih key cs fun r cs => k (.node key l r) cs)

theorem build_eq (d o : Nat) (cs : List Nat) : ∃ t, (∀ k, build d o cs k = k t (cs.drop (2 ^ d))) ∧
    ∀ i, o ≤ i → i < o + 2 ^ d → t.get i = cs.getD (i - o) 2 := by
  induction d generalizing o cs with
  | zero =>
    cases cs with
    | nil => exact ⟨.leaf 2, fun _ => rfl, fun i _ _ => by simp [Tree.get_leaf]⟩
    | cons c cs =>
      refine ⟨.leaf c, fun _ => rfl, fun i h g => ?_⟩
      have : i - o = 0 := by omega
      simp [Tree.get_leaf, this]
  | succ d ih =>
    obtain ⟨l, hl, gl⟩ := ih o cs
    obtain ⟨r, hr, gr⟩ := ih (o + 2 ^ d) (cs.drop (2 ^ d))
    have p : 2 ^ (d+1) = 2 ^ d + 2 ^ d := by omega
    refine ⟨.node (o + 2 ^ d) l r, ?_, ?_⟩
    · intro k
      have e : build (d+1) o cs k = force (o + 2 ^ d) fun key =>
          build d o cs fun l cs => build d key cs fun r cs => k (.node key l r) cs := rfl
      rw [e, force_eq, hl, hr, List.drop_drop, p]
    · intro i h g
      rw [Tree.get_node]
      split
      · rw [gr i (by omega) (by omega), List.getD_eq_getElem?_getD, List.getElem?_drop, List.getD_eq_getElem?_getD]
        congr 2; omega
      · exact gl i h (by omega)

/-! ## Numbers in fixed-width fields -/

/-- The clause of the next fields. -/
noncomputable def maskOf (w : Nat) (count : Nat) : Nat → Nat :=
  @Nat.rec (fun _ => Nat → Nat) (fun _ => 0)
    (fun _ ih n => Nat.lor (Nat.shiftLeft 1 (Nat.land n (Nat.pred (Nat.shiftLeft 1 w)))) (ih (Nat.shiftRight n w))) count

/-- The clauses in one stream, in reverse. Each is one more than its length, then its
literals. A zero ends the stream. -/
noncomputable def readStream (w : Nat) (next : List Nat → Bool) (fuel : Nat) : Nat → List Nat → Bool :=
  @Nat.rec (fun _ => Nat → List Nat → Bool) (fun _ _ => false)
    (fun _ ih n acc => read w n fun count n =>
      @Nat.rec (fun _ => Bool) (next acc) (fun count _ =>
        force (Nat.shiftRight n (Nat.mul w count)) fun rest => ih rest (maskOf w count n :: acc)) count) fuel

/-- Enough for any stream. -/
def fuel : Nat := 100000

noncomputable def readMasks (w : Nat) (streams : List Nat) : List Nat → (List Nat → Bool) → Bool :=
  @List.rec Nat (fun _ => List Nat → (List Nat → Bool) → Bool) (fun acc k => k acc)
    (fun n _ next acc k => readStream w (fun acc => next acc k) fuel n acc) streams

/-! ## Unit propagation -/

/-- Propagate listed clauses. Each hint is the number of a clause and the one
literal of it that is not yet false. The last clause must have none.
`known` holds literals that are false. -/
noncomputable def propagate (clause : Nat → Nat) (limit w full count : Nat) :
    Nat → Nat → (Nat → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → Nat → (Nat → Bool) → Bool) (fun _ _ _ => false)
    (fun _ ih n known k => force (Nat.land n full) fun h => force (Nat.shiftRight n (Nat.add w w)) fun next =>
      test (Nat.ble limit h) false <|
      test (Nat.beq (Nat.xor (clause h) (Nat.land (clause h) known))
          (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight n w) full)))
        (force (Nat.xor (Nat.lor known (Nat.shiftLeft 1 (Nat.xor (Nat.land (Nat.shiftRight n w) full) 1)))
          (Nat.shiftLeft h 32)) fun known => ih next known k)
        (test (Nat.beq (Nat.xor (clause h) (Nat.land (clause h) known)) 0) (k next) false)) count

theorem propagate_succ (clause : Nat → Nat) (limit w full count n known : Nat) (k : Nat → Bool) :
    propagate clause limit w full (count+1) n known k =
      (let h := n &&& full
       let l := (n >>> w) &&& full
       let rest := clause h ^^^ (clause h &&& known)
       if limit ≤ h then false else
       if rest = 1 <<< l then
         propagate clause limit w full count (n >>> (w+w)) ((known ||| 1 <<< (l ^^^ 1)) ^^^ (h <<< 32)) k
       else if rest = 0 then k (n >>> (w+w)) else false) := by
  have e : propagate clause limit w full (count+1) n known k =
      (force (Nat.land n full) fun h => force (Nat.shiftRight n (Nat.add w w)) fun next =>
      test (Nat.ble limit h) false <|
      test (Nat.beq (Nat.xor (clause h) (Nat.land (clause h) known))
          (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight n w) full)))
        (force (Nat.xor (Nat.lor known (Nat.shiftLeft 1 (Nat.xor (Nat.land (Nat.shiftRight n w) full) 1)))
          (Nat.shiftLeft h 32)) fun known => propagate clause limit w full count next known k)
        (test (Nat.beq (Nat.xor (clause h) (Nat.land (clause h) known)) 0) (k next) false)) := rfl
  rw [e]
  simp only [force_eq, test_eq, beq_iff, ble_iff]
  rfl

/-- A serial number does not reach the literals. -/
theorem serial_testBit {h l : Nat} (small : h < 2 ^ 32) (high : 64 ≤ l) :
    h.testBit l = false ∧ (h <<< 32).testBit l = false := by
  have a : ∀ j, 32 ≤ j → h.testBit j = false := fun j g =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by omega) g))
  exact ⟨a l (by omega), by rw [Nat.testBit_shiftLeft, a _ (by omega), Bool.and_false]⟩

theorem propagate_sound {v : Valuation} {clause : Nat → Nat} {limit w full : Nat} (small : limit ≤ 2 ^ 32)
    (ok : ∀ i, i < limit → Holds v (clause i)) (count n known : Nat) (k : Nat → Bool)
    (false_ : ∀ l, 64 ≤ l → known.testBit l = true → lit v l = false) :
    propagate clause limit w full count n known k = false := by
  induction count generalizing n known with
  | zero => rfl
  | succ count ih =>
    rw [propagate_succ]
    dsimp only
    generalize n &&& _ = h
    generalize n >>> (w+w) = next
    generalize (n >>> w) &&& _ = p
    split
    · rfl
    · next bound =>
      obtain ⟨l, high, inside, yes⟩ := ok h (by omega)
      have free : known.testBit l = false := by
        cases e : known.testBit l with
        | false => rfl
        | true => rw [false_ l high e] at yes; cases yes
      have stays : (clause h ^^^ (clause h &&& known)).testBit l = true := by simp [inside, free]
      split
      · next one =>
        apply ih
        intro j big hj
        rw [Nat.testBit_xor, (serial_testBit (by omega) big).2, Bool.xor_false, Nat.testBit_or,
          Bool.or_eq_true] at hj
        rcases hj with hj | hj
        · exact false_ j big hj
        · rw [one_shiftLeft_testBit, decide_eq_true_eq] at hj
          rw [one, one_shiftLeft_testBit, decide_eq_true_eq] at stays
          have := lit_flip v l
          rw [flip] at this
          rw [hj, ← stays, this, yes]; rfl
      · split
        · next z => rw [z] at stays; simp at stays
        · rfl

/-- Check the derived clauses of one stream in order. Each has its number of hints, then
the hints. A zero ends the stream. Success needs a derived empty clause. -/
noncomputable def verifyStream (clause : Nat → Nat) (w full : Nat) (next : Nat → List Nat → Bool) (fuel : Nat) :
    Nat → Nat → List Nat → Bool :=
  @Nat.rec (fun _ => Nat → Nat → List Nat → Bool) (fun _ _ _ => false)
    (fun _ ih n i ds => read w n fun count n =>
      @Nat.rec (fun _ => Bool) (next i ds) (fun _ _ =>
        @List.rec Nat (fun _ => Bool) false (fun d ds _ =>
          force (Nat.lor (Nat.lor d (Nat.shiftLeft 1 64)) (Nat.shiftLeft i 32)) fun known =>
          propagate clause i w full count n known fun n =>
            test (Nat.beq d 0) true (force (Nat.succ i) fun i => ih n i ds)) ds) count) fuel

noncomputable def verify (clause : Nat → Nat) (w full : Nat) (streams : List Nat) : Nat → List Nat → Bool :=
  @List.rec Nat (fun _ => Nat → List Nat → Bool) (fun _ _ => false)
    (fun n _ next i ds => verifyStream clause w full next fuel n i ds) streams

theorem propagate_any (clause : Nat → Nat) (i w full count n known : Nat) (k : Nat → Bool) (h : ∀ n, k n = false) :
    propagate clause i w full count n known k = false := by
  induction count generalizing n known with
  | zero => rfl
  | succ count step =>
    rw [propagate_succ]
    dsimp only
    split
    · rfl
    · split
      · exact step _ _
      · split
        · exact h _
        · rfl

theorem verify_sound {v : Valuation} (zero : v 32 = false) {clause : Nat → Nat} {w full : Nat}
    (streams : List Nat) (i : Nat) (ds : List Nat) (room : i + ds.length ≤ 2 ^ 32)
    (known : ∀ j, j < i → Holds v (clause j))
    (named : ∀ j (h : j < ds.length), clause (i + j) = ds[j]) :
    verify clause w full streams i ds = false := by
  induction streams generalizing i ds with
  | nil => rfl
  | cons n rest next =>
    change verifyStream clause w full (verify clause w full rest) fuel n i ds = false
    generalize fuel = fuel
    induction fuel generalizing n i ds with
    | zero => rfl
    | succ fuel ih =>
      change read w n _ = false
      rw [read_eq]
      generalize Nat.land n _ = count
      generalize Nat.shiftRight n w = n
      cases count with
      | zero => exact next i ds room known named
      | succ count =>
        cases ds with
        | nil => rfl
        | cons d ds =>
          dsimp only
          rw [List.length_cons] at room
          rw [force_eq]
          -- The derived clause holds, or propagation could not have failed it.
          by_cases yes : Holds v d
          · apply propagate_any
            intro n
            rw [test_eq, ite_eq_right, force_eq]
            · refine ih _ _ _ (by omega) ?_ ?_
              · intro j hj
                rcases Nat.lt_succ_iff_lt_or_eq.mp hj with g | g
                · exact known j g
                · subst g
                  have := named 0 (Nat.succ_pos _)
                  simp only [Nat.add_zero, List.getElem_cons_zero] at this
                  rw [this]; exact yes
              · intro j hj
                have := named (j+1) (Nat.succ_lt_succ hj)
                rw [List.getElem_cons_succ] at this
                rw [← this]; congr 1; omega
            · rw [beq_iff]; intro e; subst e
              obtain ⟨l, _, h, _⟩ := yes; simp at h
          · apply propagate_sound (by omega) known
            intro l high hl
            simp only [lor_eq, shl_eq] at hl
            rw [Nat.testBit_or, (serial_testBit (by omega) high).2, Bool.or_false, Nat.testBit_or,
              Bool.or_eq_true] at hl
            rcases hl with hl | hl
            · cases e : lit v l with
              | false => rfl
              | true => exact absurd ⟨l, high, hl, e⟩ yes
            · rw [one_shiftLeft_testBit, decide_eq_true_eq] at hl
              subst hl; simp [lit, zero]

/-! ## Whole proofs -/

noncomputable def append (a b : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) b (fun x _ ih => x :: ih) a

theorem append_eq (a b : List Nat) : append a b = a ++ b := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (x :: ·) ih

/-- The masks of the clauses, then a list of masks. -/
noncomputable def masks (t : Index) (cs : List Clause) (rest : List Nat) : List Nat :=
  @List.rec Clause (fun _ => List Nat) rest (fun c _ ih => c.mask t :: ih) cs

theorem masks_eq (t : Index) (cs : List Clause) (rest : List Nat) : masks t cs rest = cs.map (·.mask t) ++ rest := by
  induction cs with
  | nil => rfl
  | cons x a ih => exact congrArg (_ :: ·) ih

/-- Unfolding this name returns the kernel to its outer loop, so a long tail
recursion does not use its stack. -/
def pass (f : List Nat → List Nat) (acc : List Nat) : List Nat := f acc

noncomputable def reverse (a : List Nat) : List Nat → List Nat :=
  @List.rec Nat (fun _ => List Nat → List Nat) (fun acc => acc) (fun x _ ih acc => pass ih (x :: acc)) a

noncomputable def count (a : List Clause) (k : Nat → Bool) : Nat → Bool :=
  @List.rec Clause (fun _ => Nat → Bool) (fun n => k n) (fun _ _ ih n => force (Nat.succ n) ih) a

theorem count_eq (a : List Clause) (k : Nat → Bool) (n : Nat) : count a k n = k (n + a.length) := by
  induction a generalizing n with
  | nil => rfl
  | cons x a ih =>
    change force (Nat.succ n) (count a k) = _
    rw [force_eq, ih, List.length_cons]; congr 1; omega

/-- All fields of a stream before a zero field. -/
noncomputable def fields (w fuel : Nat) (rest : List Nat) : Nat → List Nat :=
  @Nat.rec (fun _ => Nat → List Nat) (fun _ => rest) (fun _ ih n =>
    @Nat.rec (fun _ => List Nat) rest (fun _ _ => Nat.land n (Nat.pred (Nat.shiftLeft 1 w)) :: ih (Nat.shiftRight n w)) n) fuel

noncomputable def numbers (w : Nat) (streams : List Nat) : List Nat :=
  @List.rec Nat (fun _ => List Nat) [] (fun n _ rest => fields w fuel rest n) streams

/-- A refutation as streams of numbers. -/
structure Steps where
  /-- Bits of one field. -/
  width : Nat
  /-- Bits of a variable number. -/
  wide : Nat
  /-- There are at most `2 ^ depth` clauses and variables. -/
  depth : Nat
  /-- The variables in use, in increasing order. -/
  used : List Nat
  clauses : List Nat
  hints : List Nat

/-- The steps derive the empty clause from the clauses. -/
noncomputable def refutes (cnf : List Clause) (p : Steps) : Bool :=
  test (Nat.ble p.depth 32) (index p.depth 1 (numbers p.wide p.used) fun short _ _ =>
    readMasks p.width p.clauses [] fun back =>
      build p.depth 0 (masks short cnf (reverse back [])) fun tree rest =>
        @List.rec Nat (fun _ => Bool)
          (count cnf (fun n => verify tree.get p.width (Nat.pred (Nat.shiftLeft 1 p.width)) p.hints n (reverse back [])) 0)
          (fun _ _ _ => false) rest) false

theorem readMasks_any (w : Nat) (s : List Nat) (acc : List Nat) (k : List Nat → Bool)
    (h : ∀ a, k a = false) : readMasks w s acc k = false := by
  induction s generalizing acc with
  | nil => exact h _
  | cons n rest next =>
    change readStream w (fun acc => readMasks w rest acc k) fuel n acc = false
    generalize fuel = fuel
    induction fuel generalizing n acc with
    | zero => rfl
    | succ fuel ih =>
      change read w n _ = false
      rw [read_eq]
      generalize Nat.land n _ = count
      cases count with
      | zero => exact next acc
      | succ count => 
        change force _ _ = false
        rw [force_eq]; exact ih _ _

/-- No valuation satisfies a refuted clause list. -/
theorem refutes_sound {cnf : List Clause} {p : Steps} (ok : refutes cnf p = true) {v : Valuation}
    (zero : v 32 = false) (sat : ∀ c ∈ cnf, c.Holds v) : False := by
  have : refutes cnf p = false := by
    rw [refutes, test_eq]
    split
    rotate_left
    · rfl
    next shallow =>
    have deep := Nat.pow_le_pow_right (n := 2) (by omega) ((ble_iff _ _).mp shallow)
    generalize numbers p.wide p.used = xs
    apply index_any xs p.depth 1 xs _ (fun j => by simp) (by omega) (by simp)
    intro short _ _ right _ _
    have zero' : behind xs v 32 = false := rfl
    apply readMasks_any
    intro back
    generalize reverse back [] = ds
    obtain ⟨t, h, g⟩ := build_eq p.depth 0 (masks short cnf ds)
    rw [h]
    rw [masks_eq] at g ⊢
    cases e : (cnf.map (·.mask short) ++ ds).drop (2 ^ p.depth) with
    | cons x xs => rfl
    | nil =>
      dsimp only
      rw [count_eq, Nat.zero_add]
      have room := List.drop_eq_nil_iff.mp e
      rw [List.length_append, List.length_map] at room
      apply verify_sound zero' _ _ _ (by omega)
      · intro j hj
        rw [g j (Nat.zero_le _) (by omega), List.getD_eq_getElem?_getD, Nat.sub_zero,
          List.getElem?_append_left (by simpa using hj), List.getElem?_map, List.getElem?_eq_getElem hj]
        exact Clause.mask_holds right zero (sat _ (List.getElem_mem hj))
      · intro j hj
        rw [g _ (Nat.zero_le _) (by omega), List.getD_eq_getElem?_getD, Nat.sub_zero,
          List.getElem?_append_right (by simp)]
        simp [hj]
  rw [ok] at this; cases this

end Verilog2Lean.Refute
