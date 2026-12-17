import Init.Data.BitVec.Bitblast
import Init.Omega

/-! Width-polymorphic reflected binary Gray code. The successor theorem
includes the wrap from the largest word to zero. -/
namespace Verilog2Lean.Gray

variable {w : Nat}

def encode (x : BitVec w) : BitVec w := x ^^^ (x >>> 1)

/-- Parallel recurrence accumulating successive higher-bit parities. -/
def parity (g : BitVec w) : Nat → BitVec w
  | 0 => 0
  | n+1 => g ^^^ (parity g n >>> 1)

def decode (g : BitVec w) := parity g w

theorem shift_twice (x : BitVec w) (n : Nat) :
    (x >>> n) >>> 1 = x >>> (n+1) := by
  ext i hi
  simp [Nat.add_assoc]

theorem parity_encode (x : BitVec w) (n : Nat) :
    parity (encode x) n = x ^^^ (x >>> n) := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [parity, ih, BitVec.ushiftRight_xor_distrib, shift_twice, encode,
      BitVec.xor_assoc, ← BitVec.xor_assoc (x >>> 1), BitVec.xor_self, BitVec.zero_xor]

theorem decode_encode (x : BitVec w) : decode (encode x) = x := by
  rw [decode,parity_encode,BitVec.ushiftRight_eq_zero (Nat.le_refl _),BitVec.xor_zero]

theorem encode_parity (g : BitVec w) (n : Nat) :
    encode (parity g n) = parity (encode g) n := by
  induction n with
  | zero => simp [encode,parity]
  | succ n ih =>
    rw [parity,parity,← ih]
    simp only [encode,BitVec.ushiftRight_xor_distrib]
    rw [BitVec.xor_assoc,BitVec.xor_assoc g,← BitVec.xor_assoc (parity g n >>> 1),
         BitVec.xor_comm (parity g n >>> 1) (g >>> 1),BitVec.xor_assoc]

theorem encode_decode (g : BitVec w) : encode (decode g) = g := by
  rw [decode,encode_parity]
  exact decode_encode g

theorem injective {x y : BitVec w} (h : encode x = encode y) : x = y := by
  simpa [decode_encode] using congrArg decode h

/-- Yosys can split out the MSB pass-through and compute a narrower XOR. -/
theorem split_msb (n : Nat) (x : BitVec (1+n)) :
    (x.extractLsb' n 1 ++ (x.extractLsb' 0 n ^^^ x.extractLsb' 1 n)) = encode x := by
  have shift : x >>> 1 = 0#1 ++ x.extractLsb' 1 n := by
    ext i hi
    simp only [BitVec.getElem_append,BitVec.getElem_ushiftRight,BitVec.getElem_extractLsb']
    split
    · rfl
    · rw [BitVec.getLsbD_of_ge x _ (by omega), BitVec.getElem_zero]
  unfold encode
  rw [shift]
  conv => rhs; lhs; rw [← BitVec.extractLsb'_append_extractLsb' (x := x)]
  rw [BitVec.xor_append, BitVec.xor_zero]

def Adjacent (x y : BitVec w) : Prop :=
  ∃ k, k < w ∧ ∀ i, (x ^^^ y).getLsbD i = decide (i = k)

/-- Binary increment changes bit i exactly when all lower bits carry. -/
theorem flipped (x : BitVec w) {i : Nat} (hi : i < w) :
    (x ^^^ (x + 1)).getLsbD i = true ↔ ∀ j < i, x.getLsbD j = true := by
  have hw : 0 < w := by omega
  rw [BitVec.getLsbD_xor,BitVec.getLsbD_add hi]
  cases i with
  | zero => simp [hw]
  | succ i =>
    have c : BitVec.carry (i+1) x 1 false = decide (∀ j ≤ i, x.getLsbD j = true) := BitVec.carry_succ_one i x hw
    rw [c]
    simp [Nat.lt_succ_iff]

private theorem last_changed (p : Nat → Bool) (first : p 0 = true)
    (down : ∀ i j, i ≤ j → p j = true → p i = true) (top : p w = false) :
    ∃ k, k < w ∧ ∀ i, p i = decide (i ≤ k) := by
  induction w with
  | zero => simp [first] at top
  | succ w ih =>
    cases h : p w with
    | false =>
      obtain ⟨k,hk,hp⟩ := ih h
      exact ⟨k,by omega,hp⟩
    | true =>
      refine ⟨w,by omega,?_⟩
      intro i
      by_cases hi : i ≤ w
      · simp [hi,down i w hi h]
      · have no : p i ≠ true := fun e => by
          have := down _ i (show w+1 ≤ i by omega) e
          simp [top] at this
        simpa [hi] using no

/-- Every successor pair differs in exactly one position, including overflow. -/
theorem successor (x : BitVec w) (hw : 0 < w) : Adjacent (encode x) (encode (x+1)) := by
  let p := (x ^^^ (x+1)).getLsbD
  have first : p 0 = true := (flipped x hw).mpr (by simp)
  have down : ∀ i j, i ≤ j → p j = true → p i = true := by
    intro i j hij hj
    have jw : j < w := by
      by_cases h : j < w
      · exact h
      · unfold p at hj
        rw [BitVec.getLsbD_of_ge _ _ (by omega)] at hj
        contradiction
    exact (flipped x (show i < w by omega)).mpr fun k hk =>
      (flipped x jw).mp hj k (by omega)
  obtain ⟨k,hk,hp⟩ := last_changed p first down (BitVec.getLsbD_of_ge _ _ (Nat.le_refl w))
  refine ⟨k,hk,?_⟩
  intro i
  have linear : encode x ^^^ encode (x+1) = encode (x ^^^ (x+1)) := by
    simp only [encode,BitVec.ushiftRight_xor_distrib]
    rw [BitVec.xor_assoc,BitVec.xor_assoc x,← BitVec.xor_assoc (x >>> 1),
        BitVec.xor_comm (x >>> 1) (x+1),BitVec.xor_assoc]
  rw [linear,encode,BitVec.getLsbD_xor,BitVec.getLsbD_ushiftRight]
  change (p i ^^ p (1+i)) = _
  rw [hp,hp]
  by_cases h : i < k
  · simp [Nat.le_of_lt h,show 1+i ≤ k by omega,Nat.ne_of_lt h]
  by_cases e : i = k
  · subst i; simp
  · simp [e,show ¬ i ≤ k by omega,show ¬ 1+i ≤ k by omega]

end Verilog2Lean.Gray
