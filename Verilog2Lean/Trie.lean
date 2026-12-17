import Std

/-!
A width table for kernel reduction of concrete circuits. Key 0 is at the
root. The keys 2k+1 and 2k+2 continue at key k in the left and right
subtrees respectively. No hashing, arrays or native evaluation are needed.
-/
namespace Verilog2Lean.Circuit

inductive Trie where
  | empty
  | node (value : Option Nat) (left right : Trie)

namespace Trie

def get : Trie → Nat → Option Nat
  | .empty, _ => none
  | .node value _ _, 0 => value
  | .node _ left right, k+1 =>
      if k % 2 = 0 then get left (k / 2) else get right (k / 2)

private def left : Trie → Trie
  | .empty => .empty
  | .node _ l _ => l

private def right : Trie → Trie
  | .empty => .empty
  | .node _ _ r => r

/-- Fuel gives structural recursion with a definitional reduction rule.
The key shrinks by at least half, so the depth is logarithmic. -/
private def insertAux : Nat → Trie → Nat → Nat → Trie
  | 0, d, _, v => .node (some v) (left d) (right d)
  | _+1, d, 0, v => .node (some v) (left d) (right d)
  | n+1, d, k+1, v =>
    if k % 2 = 0 then
      .node (get d 0) (insertAux n (left d) (k / 2) v) (right d)
    else
      .node (get d 0) (left d) (insertAux n (right d) (k / 2) v)

def put (d : Trie) (i v : Nat) : Trie := insertAux i d i v

@[simp] theorem get_empty (i : Nat) : get empty i = none := rfl

private theorem get_succ (d : Trie) (k : Nat) :
    get d (k+1) = if k % 2 = 0 then get (left d) (k / 2) else get (right d) (k / 2) := by
  cases d <;> simp [get, left, right]

private theorem lookupAux (n : Nat) (d : Trie) (i v j : Nat) (bound : i ≤ n) :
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

theorem get_put (d : Trie) (i v j : Nat) :
    get (put d i v) j = if i = j then some v else get d j :=
  lookupAux i d i v j (Nat.le_refl _)

end Trie
end Verilog2Lean.Circuit
