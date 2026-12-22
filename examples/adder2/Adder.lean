import Std

theorem wraps : ∀ a b : BitVec 2,
    (a + b).toNat = (a.toNat + b.toNat) % 4 := by
  decide +kernel

example : ((3 + 1 : BitVec 2)).toNat ≠ 3 + 1 := by
  decide +kernel

theorem exactSum : ∀ a b : BitVec 2,
    (a.zeroExtend 3 + b.zeroExtend 3).toNat =
      a.toNat + b.toNat := by
  decide +kernel

#print axioms wraps
#print axioms exactSum
