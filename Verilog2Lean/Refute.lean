/-!
Refutation of clause sets, checked by reverse unit propagation.

A literal is a natural number: `2*v` for variable v and `2*v+1` for its
negation. Variable 0 is always false, so 0 and 1 are the constants. A clause
is a bit mask over literals, and so is the set of literals known to be false.
One propagation step is a few operations on natural numbers. Lean's kernel
computes these directly, which makes solver proofs with many steps practical
without native evaluation or a further axiom.
-/
namespace Verilog2Lean.Refute

abbrev Valuation := Nat → Bool

def lit (v : Valuation) (l : Nat) : Bool := v (l / 2) ^^ decide (l % 2 = 1)

/-- Some literal in the mask is true. -/
def Holds (v : Valuation) (m : Nat) : Prop := ∃ l, m.testBit l = true ∧ lit v l = true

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

theorem holds_mask {v : Valuation} {ls : List Nat} : Holds v (mask ls) ↔ ∃ l ∈ ls, lit v l = true := by
  simp [Holds, mask_testBit]

def flip (l : Nat) : Nat := if l % 2 = 0 then l + 1 else l - 1

theorem lit_flip (v : Valuation) (l : Nat) : lit v (flip l) = !(lit v l) := by
  have h : flip l = if l % 2 = 0 then l + 1 else l - 1 := rfl
  rw [h]
  unfold lit
  split
  · next h =>
    have a : (l + 1) / 2 = l / 2 := by omega
    have b : (l + 1) % 2 = 1 := by omega
    rw [a, b, h]; simp
  · next h =>
    have a : (l - 1) / 2 = l / 2 := by omega
    have b : (l - 1) % 2 = 0 := by omega
    have c : l % 2 = 1 := by omega
    rw [a, b, c]; simp

/-- Propagate the listed clauses. `known` holds literals that are false. -/
def propagate (clause : Nat → Nat) (limit : Nat) : List Nat → Nat → Bool
  | [], _ => false
  | h :: hs, known =>
    if h < limit then
      let c := clause h
      let rest := c ^^^ (c &&& known)
      if rest = 0 then true
      else
        let l := rest.log2
        if rest = 1 <<< l then propagate clause limit hs (known ||| 1 <<< flip l) else false
    else false

theorem propagate_sound {v : Valuation} {clause : Nat → Nat} {limit : Nat}
    (ok : ∀ i, i < limit → Holds v (clause i)) (hints : List Nat) (known : Nat)
    (false_ : ∀ l, known.testBit l = true → lit v l = false) :
    propagate clause limit hints known = false := by
  induction hints generalizing known with
  | nil => rfl
  | cons h hs ih =>
    unfold propagate
    split
    · next small =>
      obtain ⟨l, inside, yes⟩ := ok h small
      have free : known.testBit l = false := by
        cases e : known.testBit l with
        | false => rfl
        | true => rw [false_ l e] at yes; cases yes
      have stays : (clause h ^^^ (clause h &&& known)).testBit l = true := by
        simp [inside, free]
      dsimp only
      split
      · next z => rw [z] at stays; simp at stays
      · split
        · next one =>
          apply ih
          intro k hk
          rw [Nat.testBit_or, Bool.or_eq_true] at hk
          rcases hk with hk | hk
          · exact false_ k hk
          · rw [one_shiftLeft_testBit, decide_eq_true_eq] at hk
            rw [one, one_shiftLeft_testBit, decide_eq_true_eq] at stays
            rw [hk, lit_flip, ← stays, yes]; rfl
        · rfl
    · rfl

/-! ## Clause storage -/

/-- A complete tree of the given depth, filled from a list. -/
inductive Tree where
  | leaf (m : Nat)
  | node (l r : Tree)

def Tree.get : Tree → Nat → Nat → Nat
  | .leaf m, _, _ => m
  | .node l r, d, i => if i < 2 ^ (d-1) then l.get (d-1) i else r.get (d-1) (i - 2 ^ (d-1))

/-- An absent clause is `true`, the mask of literal 1. -/
def fill : Nat → List (List Nat) → Tree × List (List Nat)
  | 0, [] => (.leaf 2, [])
  | 0, c :: cs => (.leaf (mask c), cs)
  | d+1, cs =>
    match fill d cs with
    | (l, rest) => match fill d rest with
      | (r, last) => (.node l r, last)

theorem fill_rest (d : Nat) (cs : List (List Nat)) : (fill d cs).2 = cs.drop (2 ^ d) := by
  induction d generalizing cs with
  | zero => cases cs <;> simp [fill]
  | succ d ih =>
    simp only [fill]
    rw [ih, ih, List.drop_drop]
    congr 1; omega

theorem fill_get (d : Nat) (cs : List (List Nat)) (i : Nat) (h : i < 2 ^ d) :
    (fill d cs).1.get d i = match cs[i]? with | some c => mask c | none => 2 := by
  induction d generalizing cs i with
  | zero =>
    have : i = 0 := by simpa using h
    subst this
    cases cs <;> simp [fill, Tree.get]
  | succ d ih =>
    simp only [fill, Tree.get, Nat.add_sub_cancel]
    split
    · next low => exact ih cs i low
    · next high =>
      have p : 2 ^ (d+1) = 2 ^ d + 2 ^ d := by omega
      rw [ih _ _ (by omega), fill_rest, List.getElem?_drop]
      have : 2 ^ d + (i - 2 ^ d) = i := by omega
      rw [this]

/-! ## Proofs -/

/-- Numbers stored in fixed-width fields. Each field holds its number plus one. -/
def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel+1, n => if n = 0 then [] else (n % 2 ^ width - 1) :: unpack width fuel (n >>> width)

structure Step where
  clause : List Nat
  hints : List Nat

def decode (width : Nat) (steps : List (Nat × Nat)) : List Step :=
  steps.map fun s => ⟨unpack width 100000 s.1, unpack width 100000 s.2⟩

def verify (clause : Nat → Nat) : Nat → List Step → Bool
  | _, [] => true
  | n, s :: ss => propagate clause n s.hints (1 ||| mask s.clause) && verify clause (n+1) ss

/-- The steps derive the empty clause from the clause list. -/
def refutes (cnf : List (List Nat)) (depth : Nat) (steps : List Step) : Bool :=
  let all := cnf ++ steps.map (·.clause)
  let tree := (fill depth all).1
  decide (all.length ≤ 2 ^ depth) && verify (tree.get depth) cnf.length steps &&
    (match steps.getLast? with | some s => s.clause.isEmpty | none => false)

theorem verify_sound {v : Valuation} (zero : v 0 = false) {clause : Nat → Nat} {n : Nat}
    {steps : List Step} (ok : verify clause n steps = true)
    (known : ∀ i, i < n → Holds v (clause i))
    (named : ∀ k (h : k < steps.length), clause (n + k) = mask (steps[k]).clause) :
    ∀ s ∈ steps, Holds v (mask s.clause) := by
  induction steps generalizing n with
  | nil => intro s h; cases h
  | cons s ss ih =>
    simp only [verify, Bool.and_eq_true] at ok
    have first : Holds v (mask s.clause) := by
      apply Classical.byContradiction
      intro no
      have := propagate_sound known s.hints (1 ||| mask s.clause) (by
        intro l hl
        rw [Nat.testBit_or, Bool.or_eq_true] at hl
        rcases hl with hl | hl
        · have : l = 0 := by simpa [Nat.testBit_one_eq_true_iff_self_eq_zero] using hl
          subst this; simp [lit, zero]
        · cases e : lit v l with
          | false => rfl
          | true => exact absurd ⟨l, hl, e⟩ no)
      rw [ok.1] at this; cases this
    intro t ht
    rcases List.mem_cons.mp ht with e | h
    · subst e; exact first
    · refine ih ok.2 ?_ ?_ t h
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with g | g
        · exact known i g
        · subst g
          have := named 0 (Nat.succ_pos _)
          simp only [Nat.add_zero, List.getElem_cons_zero] at this
          rw [this]; exact first
      · intro k hk
        have := named (k+1) (Nat.succ_lt_succ hk)
        rw [List.getElem_cons_succ] at this
        rw [← this]; congr 1; omega

/-- No valuation satisfies a refuted clause list. -/
theorem refutes_sound {cnf : List (List Nat)} {depth : Nat} {steps : List Step}
    (ok : refutes cnf depth steps = true) {v : Valuation} (zero : v 0 = false)
    (sat : ∀ c ∈ cnf, ∃ l ∈ c, lit v l = true) : False := by
  simp only [refutes, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨room, checked⟩, last⟩ := ok
  have length : (cnf ++ steps.map (·.clause)).length = cnf.length + steps.length := by simp
  have all := verify_sound zero checked (by
      intro i hi
      rw [fill_get _ _ _ (by omega), List.getElem?_append_left hi, List.getElem?_eq_getElem hi]
      exact holds_mask.mpr (sat _ (List.getElem_mem hi)))
    (by
      intro k hk
      rw [fill_get _ _ _ (by omega), List.getElem?_append_right (by omega)]
      simp [hk])
  split at last
  · next s e =>
    have := all s (List.mem_of_getLast? e)
    rw [List.isEmpty_iff.mp last] at this
    obtain ⟨l, h, _⟩ := holds_mask.mp this
    cases h
  · cases last

end Verilog2Lean.Refute
