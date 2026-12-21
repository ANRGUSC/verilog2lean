import Generated.CBigger

/-! The software side of the PicoRV32 unsigned maximum check.
The ELF loader is external. Here Lean checks the actual little-endian words
in RV2Lean's execution image and proves its return value for both branch paths. -/

open Machine.RiscV RV2Lean
namespace PicoMax

abbrev U32 := Fin (2^32)

theorem rom :
    CBigger.image.base = 0x80010000 ∧
    CBigger.image.entry = 0x80010000 ∧
    CBigger.image.text.map RV2Lean.word =
      [0x00a5e463, 0x00058513, 0x00008067] := by
  exact ⟨rfl, rfl, rfl⟩

theorem unsigned_max (x y : U32) (z : Nat) (s : State) :
    Correct CBigger.image (enter 0x80010000 x.val y.val z s)
      (if x.val < y.val then y.val else x.val) := by
  have hx : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt
  have hy : mask y.val = y.val := Nat.mod_eq_of_lt y.isLt
  have h := CBigger.scalar_correct x.val y.val z s
  have result : CBigger.scalar x.val y.val z =
      (if x.val < y.val then y.val else x.val) := by
    simp only [CBigger.scalar, hx, hy]
    split <;> split <;> omega
  rw [result] at h
  exact h

/-- The monitor compares unsigned Verilog words. The same words, after
the boot LUI and ADDI, are the arguments observed by the linked ELF. -/
def loaded (x : BitVec 32) : BitVec 32 :=
  (((x + 0x800) >>> 12) <<< 12) + (x.extractLsb' 0 12).signExtend 32

theorem boot (x : BitVec 32) : loaded x = x := by
  unfold loaded
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_signExtend, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have msb : x.getMsbD 20 = decide (x.toNat / 2048 % 2 = 1) := by
    rw [BitVec.getMsbD_eq_getLsbD]
    exact Nat.testBit_eq_decide_div_mod_eq (i := 11) (x := x.toNat)
  rw [msb]
  split <;> simp_all only [decide_eq_true_eq] <;> omega

def expected (x y : BitVec 32) := if x < y then y else x

theorem store_spec (x y : BitVec 32) (z : Nat) (s : State) :
    Correct CBigger.image (enter 0x80010000 (loaded x).toNat (loaded y).toNat z s)
      (expected x y).toNat := by
  rw [boot, boot]
  have h := unsigned_max x.toFin y.toFin z s
  unfold expected
  split <;> rename_i hxy
  · rw [ite_eq_left (show x.toFin.val < y.toFin.val from hxy)] at h
    exact h
  · rw [ite_eq_right (show ¬ x.toFin.val < y.toFin.val from hxy)] at h
    exact h

#print axioms PicoMax.boot
#print axioms PicoMax.store_spec
#print axioms PicoMax.rom
#print axioms PicoMax.unsigned_max
/-- Each entry is the retired PC, successor PC and architectural a0
after the instruction. A missing machine step gives no trace. -/
def observePath (step : Action) : Nat → State → Option (List (Nat × Nat × Nat))
  | 0, _ => some []
  | n+1, s => do
    let t ← step s
    let rest ← observePath step n t
    return (s.pc, t.pc, read t 10) :: rest

def path (x y : Nat) : List (Nat × Nat × Nat) :=
  if y < x then [(0x80010000, 0x80010008, x), (0x80010008, 0, x)]
  else [(0x80010000, 0x80010004, x), (0x80010004, 0x80010008, y), (0x80010008, 0, y)]

set_option maxHeartbeats 2000000 in
theorem retirement_path (x y : U32) (z : Nat) (s : State) :
    observePath (machine CBigger.image) (path x.val y.val).length
      (enter CBigger.image.entry x.val y.val z s) = some (path x.val y.val) := by
  have hx : mask x.val = x.val := Nat.mod_eq_of_lt x.isLt
  have hy : mask y.val = y.val := Nat.mod_eq_of_lt y.isLt
  let init := enter CBigger.image.entry x.val y.val z s
  let step := dispatch CBigger.image.base CBigger.blocks
  have atPC (t : State) (pc i : Nat) (hp : t.pc = pc)
      (hi : index CBigger.image.base pc = some i) :
      step t = (CBigger.blocks[i]?).bind (fun f => f t) := by
    unfold step dispatch
    rw [hp, hi]
    rfl
  have first : step init = some (if y.val < x.val then {init with pc := 0x80010008} else next init) := by
    rw [atPC init 0x80010000 0 rfl (by rfl)]
    change some (if mask y.val < mask x.val then branchOrTrap init 8 else next init) = _
    rw [hx, hy, taken init 2147549184 8 2147549192 rfl rfl rfl]
  rw [specialize CBigger.checked]
  change observePath step _ init = _
  unfold path
  split
  next h =>
    rw [ite_eq_left h] at first
    let t := {init with pc := 0x80010008}
    have last : step t = some {t with pc := 0} := by
      rw [atPC t 0x80010008 2 rfl (by rfl)]
      exact ret_zero t rfl
    change step t = some _ at last
    unfold t at last
    simp only [List.length_cons, List.length_nil, observePath, first, Option.bind_eq_bind,
      Option.bind_some, last, pure]
    change some [(0x80010000, 0x80010008, mask x.val), (0x80010008, 0, mask x.val)] = _
    rw [hx]
  next h =>
    rw [ite_eq_right h] at first
    let u := next (write (next init) 10 (addImm (mask y.val) 0))
    have second : step (next init) = some u := by
      rw [atPC (next init) 0x80010004 1 rfl (by rfl)]
      rfl
    have last : step u = some {u with pc := 0} := by
      rw [atPC u 0x80010008 2 rfl (by rfl)]
      exact ret_zero u rfl
    simp only [List.length_cons, List.length_nil, observePath, first, Option.bind_eq_bind,
      Option.bind_some, second, last, pure]
    change some [(0x80010000, 0x80010004, mask x.val),
      (0x80010004, 0x80010008, mask (mask (addImm (mask y.val) 0))),
      (0x80010008, 0, mask (mask (addImm (mask y.val) 0)))] = _
    simp only [mask_mask, move]
    rw [hx, hy]

#print axioms retirement_path
end PicoMax
