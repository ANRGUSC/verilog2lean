import Std

/-!
A lookup table for kernel reduction of concrete circuits. Key 0 is at the
root. The keys 2k+1 and 2k+2 continue at key k in the left and right
subtrees respectively. No hashing, arrays or native evaluation are needed.
-/
namespace Verilog2Lean.Circuit

inductive Trie (α : Type) where
  | empty
  | node (value : Option α) (left right : Trie α)

namespace Trie

variable {α : Type}

def get : Trie α → Nat → Option α
  | .empty, _ => none
  | .node value _ _, 0 => value
  | .node _ left right, k+1 =>
      if k % 2 = 0 then get left (k / 2) else get right (k / 2)

private def left : Trie α → Trie α
  | .empty => .empty
  | .node _ l _ => l

private def right : Trie α → Trie α
  | .empty => .empty
  | .node _ _ r => r

/-- Fuel gives structural recursion with a definitional reduction rule.
The key shrinks by at least half, so the depth is logarithmic. -/
private def insertAux : Nat → Trie α → Nat → α → Trie α
  | 0, d, _, v => .node (some v) (left d) (right d)
  | _+1, d, 0, v => .node (some v) (left d) (right d)
  | n+1, d, k+1, v =>
    if k % 2 = 0 then
      .node (get d 0) (insertAux n (left d) (k / 2) v) (right d)
    else
      .node (get d 0) (left d) (insertAux n (right d) (k / 2) v)

def put (d : Trie α) (i : Nat) (v : α) : Trie α := insertAux i d i v

@[simp] theorem get_empty (i : Nat) : get (empty : Trie α) i = none := rfl

private theorem get_succ (d : Trie α) (k : Nat) :
    get d (k+1) = if k % 2 = 0 then get (left d) (k / 2) else get (right d) (k / 2) := by
  cases d <;> simp [get, left, right]

private theorem lookupAux (n : Nat) (d : Trie α) (i : Nat) (v : α) (j : Nat) (bound : i ≤ n) :
    get (insertAux n d i v) j = if i = j then some v else get d j := by
  induction n generalizing d i j with
  | zero =>
    have z : i = 0 := by omega
    subst i
    cases j with
    | zero => rfl
    | succ j => rw [get_succ d]; rfl
  | succ n ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => rw [get_succ d]; rfl
    | succ i =>
      have small : i / 2 ≤ n := by omega
      cases j with
      | zero => simp only [insertAux]; split <;> rfl
      | succ j =>
        rw [get_succ d, insertAux]
        by_cases hi : i % 2 = 0 <;> by_cases hj : j % 2 = 0
        · have same : i + 1 = j + 1 ↔ i / 2 = j / 2 := by omega
          simp only [hi, hj, ite_true, get, ih _ _ _ small, same]
        · have diff : i + 1 ≠ j + 1 := by omega
          simp only [hi, hj, ite_true, ite_false, get, diff]
        · have diff : i + 1 ≠ j + 1 := by omega
          simp only [hi, hj, ite_true, ite_false, get, diff]
        · have same : i + 1 = j + 1 ↔ i / 2 = j / 2 := by omega
          simp only [hi, hj, ite_false, get, ih _ _ _ small, same]

theorem get_put (d : Trie α) (i : Nat) (v : α) (j : Nat) :
    get (put d i v) j = if i = j then some v else get d j :=
  lookupAux i d i v j (Nat.le_refl _)

/-! The same operations with recursors and `Nat` primitives, for long
reductions in the kernel. -/

noncomputable def find (t : Trie α) : Nat → Option α :=
  @Trie.rec α (fun _ => Nat → Option α) (fun _ => none)
    (fun v _ _ l r i => @Nat.rec (fun _ => Option α) v (fun k _ =>
      @Bool.rec (fun _ => Option α) (r (Nat.shiftRight k 1)) (l (Nat.shiftRight k 1)) (Nat.beq (Nat.land k 1) 0)) i) t

private theorem even_test (k : Nat) (a b : β) :
    @Bool.rec (fun _ => β) a b (Nat.beq (Nat.land k 1) 0) = if k % 2 = 0 then b else a := by
  have : Nat.land k 1 = k % 2 := Nat.and_one_is_mod k
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> rfl

theorem find_eq (t : Trie α) (i : Nat) : find t i = get t i := by
  induction t generalizing i with
  | empty => rfl
  | node v l r hl hr =>
    cases i with
    | zero => rfl
    | succ k =>
      change @Bool.rec (fun _ => Option α) (find r (k >>> 1)) (find l (k >>> 1)) (Nat.beq (Nat.land k 1) 0) = _
      rw [even_test, hl, hr, get]; rfl

noncomputable def split (t : Trie α) (k : Option α → Trie α → Trie α → Trie α) : Trie α :=
  @Trie.rec α (fun _ => Trie α) (k none .empty .empty) (fun v l r _ _ => k v l r) t

private noncomputable def storeAux (v : α) (n : Nat) : Trie α → Nat → Trie α :=
  @Nat.rec (fun _ => Trie α → Nat → Trie α) (fun t _ => split t fun _ l r => .node (some v) l r)
    (fun _ ih t i => split t fun u l r => @Nat.rec (fun _ => Trie α) (.node (some v) l r) (fun k _ =>
      @Bool.rec (fun _ => Trie α) (.node u l (ih r (Nat.shiftRight k 1))) (.node u (ih l (Nat.shiftRight k 1)) r)
        (Nat.beq (Nat.land k 1) 0)) i) n

noncomputable def store (t : Trie α) (i : Nat) (v : α) : Trie α := storeAux v i t i

private theorem split_eq (t : Trie α) (k : Option α → Trie α → Trie α → Trie α) :
    split t k = k (get t 0) (left t) (right t) := by cases t <;> rfl

private theorem storeAux_eq (v : α) (n : Nat) (t : Trie α) (i : Nat) : storeAux v n t i = insertAux n t i v := by
  induction n generalizing t i with
  | zero => cases t <;> rfl
  | succ n ih =>
    have e : storeAux v (n+1) t i = split t fun u l r => @Nat.rec (fun _ => Trie α) (.node (some v) l r) (fun k _ =>
        @Bool.rec (fun _ => Trie α) (.node u l (storeAux v n r (Nat.shiftRight k 1)))
          (.node u (storeAux v n l (Nat.shiftRight k 1)) r) (Nat.beq (Nat.land k 1) 0)) i := rfl
    rw [e, split_eq]
    cases i with
    | zero => rfl
    | succ k =>
      change @Bool.rec (fun _ => Trie α) (.node (get t 0) (left t) (storeAux v n (right t) (k >>> 1)))
        (.node (get t 0) (storeAux v n (left t) (k >>> 1)) (right t)) (Nat.beq (Nat.land k 1) 0) = _
      rw [even_test, ih, ih, insertAux]; rfl

theorem store_eq (t : Trie α) (i : Nat) (v : α) : store t i v = put t i v := storeAux_eq v i t i

end Trie
end Verilog2Lean.Circuit
