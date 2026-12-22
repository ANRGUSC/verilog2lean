import Verilog2Lean.Validate

/-!
  Four-state semantics for the typed expression language, with explicit X/Z
  encoding. A compiler theorem connects this semantics on known inputs to
  two-state execution. The final section models ordered nonblocking updates.
-/
namespace Verilog2Lean.Logic

open Verilog2Lean.Circuit

inductive Bit where
  | zero | one | x | z
  deriving Repr, DecidableEq

namespace Bit

def decode : Bool → Bool → Bit
  | false, false => .zero
  | true,  false => .one
  | false, true  => .x
  | true,  true  => .z

def inv : Bit → Bit
  | .zero => .one
  | .one => .zero
  | _ => .x

def band : Bit → Bit → Bit
  | .zero, _ | _, .zero => .zero
  | .one, .one => .one
  | _, _ => .x

def bor : Bit → Bit → Bit
  | .one, _ | _, .one => .one
  | .zero, .zero => .zero
  | _, _ => .x

def bxor : Bit → Bit → Bit
  | .zero, .zero | .one, .one => .zero
  | .zero, .one | .one, .zero => .one
  | _, _ => .x

/-- Integral conditional with an ambiguous selector, IEEE 1800-2017 Table 11-20. -/
def merge : Bit → Bit → Bit
  | .zero, .zero => .zero
  | .one, .one => .one
  | _, _ => .x

/-- Resolution of ordinary wire drivers with equal non-Z strengths. -/
def resolve : Bit → Bit → Bit
  | .z, b => b
  | a, .z => a
  | .zero, .zero => .zero
  | .one, .one => .one
  | _, _ => .x

theorem resolve_comm (a b : Bit) : resolve a b = resolve b a := by
  cases a <;> cases b <;> rfl

theorem resolve_assoc (a b c : Bit) :
    resolve (resolve a b) c = resolve a (resolve b c) := by
  cases a <;> cases b <;> cases c <;> rfl

def wire (drivers : List Bit) : Bit := drivers.foldr resolve .z

theorem wire_append (xs ys : List Bit) :
    wire (xs ++ ys) = resolve (wire xs) (wire ys) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change resolve a (wire (xs ++ ys)) = resolve (resolve a (wire xs)) (wire ys)
    rw [ih, resolve_assoc]

end Bit

/-- A mask bit is set exactly for X and Z. In masked positions data separates
    X (0) from Z (1). Bit zero is the least significant bit. -/
structure Word (w : Nat) where
  data : BitVec w
  mask : BitVec w
  deriving Repr, DecidableEq

namespace Word

variable {w m n : Nat}

def known (x : BitVec w) : Word w := ⟨x, 0⟩
def allX (w : Nat) : Word w := ⟨0, BitVec.allOnes w⟩
def allZ (w : Nat) : Word w := ⟨BitVec.allOnes w, BitVec.allOnes w⟩
def bit (a : Word w) (i : Fin w) : Bit := Bit.decode a.data[i.val] a.mask[i.val]
def ones (a : Word w) : BitVec w := a.data &&& ~~~a.mask
def zeros (a : Word w) : BitVec w := ~~~a.data &&& ~~~a.mask

def inv (a : Word w) : Word w := ⟨a.zeros, a.mask⟩

def band (a b : Word w) : Word w :=
  ⟨a.ones &&& b.ones, (a.mask ||| b.mask) &&& ~~~(a.zeros ||| b.zeros)⟩

def bor (a b : Word w) : Word w :=
  ⟨a.ones ||| b.ones, (a.mask ||| b.mask) &&& ~~~(a.ones ||| b.ones)⟩

def bxor (a b : Word w) : Word w :=
  let unknown := a.mask ||| b.mask
  ⟨(a.data ^^^ b.data) &&& ~~~unknown, unknown⟩

def merge (a b : Word w) : Word w :=
  ⟨a.ones &&& b.ones, a.mask ||| b.mask ||| (a.data ^^^ b.data)⟩

def mux (s : Word 1) (a b : Word w) : Word w :=
  if s.mask = 0 then (if s.data = 1 then a else b) else merge a b

/-- A procedural if takes its true branch only for a definite true bit. -/
def branch (s : Word 1) (a b : Word w) : Word w :=
  if s = known 1 then a else b

theorem inv_bit (a : Word w) (i : Fin w) : (inv a).bit i = (a.bit i).inv := by
  simp [bit, inv, zeros]
  cases a.data[i.val] <;> cases a.mask[i.val] <;> rfl

theorem band_bit (a b : Word w) (i : Fin w) :
    (band a b).bit i = (a.bit i).band (b.bit i) := by
  simp [bit, band, ones, zeros]
  cases a.data[i.val] <;> cases a.mask[i.val] <;>
    cases b.data[i.val] <;> cases b.mask[i.val] <;> rfl

theorem bor_bit (a b : Word w) (i : Fin w) :
    (bor a b).bit i = (a.bit i).bor (b.bit i) := by
  simp [bit, bor, ones]
  cases a.data[i.val] <;> cases a.mask[i.val] <;>
    cases b.data[i.val] <;> cases b.mask[i.val] <;> rfl

theorem bxor_bit (a b : Word w) (i : Fin w) :
    (bxor a b).bit i = (a.bit i).bxor (b.bit i) := by
  simp [bit, bxor]
  cases a.data[i.val] <;> cases a.mask[i.val] <;>
    cases b.data[i.val] <;> cases b.mask[i.val] <;> rfl

theorem merge_bit (a b : Word w) (i : Fin w) :
    (merge a b).bit i = (a.bit i).merge (b.bit i) := by
  simp [bit, merge, ones]
  cases a.data[i.val] <;> cases a.mask[i.val] <;>
    cases b.data[i.val] <;> cases b.mask[i.val] <;> rfl

def bin (op : Binary) (a b : Word w) : Word w :=
  match op with
  | .and => a.band b
  | .or => a.bor b
  | .xor => a.bxor b
  | .shl =>
    if b.mask = 0 then ⟨a.data <<< b.data.toNat, a.mask <<< b.data.toNat⟩ else allX _
  | .lshr =>
    if b.mask = 0 then ⟨a.data >>> b.data.toNat, a.mask >>> b.data.toNat⟩ else allX _
  | .ashr =>
    if b.mask = 0 then
      ⟨a.data.sshiftRight b.data.toNat, a.mask.sshiftRight b.data.toNat⟩
    else allX _
  | .add | .sub | .mul | .udiv | .urem | .sdiv | .srem =>
    if a.mask = 0 ∧ b.mask = 0 then known (op.apply a.data b.data) else allX _

/-- Equality is definitely false if a pair of known bits disagree. -/
def cmp (op : Cmp) (a b : Word w) : Word 1 :=
  if a.mask = 0 ∧ b.mask = 0 then known (op.apply a.data b.data)
  else if op = .eq ∧ ((a.data ^^^ b.data) &&& ~~~(a.mask ||| b.mask)) ≠ 0 then
    known 0
  else allX _

def caseEq (a b : Word w) : Word 1 := known (BitVec.ofBool (decide (a = b)))

def cat (a : Word m) (b : Word n) : Word (m+n) :=
  ⟨a.data ++ b.data, a.mask ++ b.mask⟩

/-- Constant part-select. Each bit outside the source becomes X. -/
def slice (lo n : Nat) (a : Word m) : Word n :=
  let outside := if lo + n ≤ m then 0 else ~~~((BitVec.allOnes m).extractLsb' lo n)
  ⟨a.data.extractLsb' lo n, a.mask.extractLsb' lo n ||| outside⟩

def zext (n : Nat) (a : Word m) : Word n := ⟨a.data.zeroExtend n, a.mask.zeroExtend n⟩
def sext (n : Nat) (a : Word m) : Word n := ⟨a.data.signExtend n, a.mask.signExtend n⟩

@[simp] theorem inv_known (a : BitVec w) : inv (known a) = known (~~~a) := by
  simp [known, inv, zeros]

@[simp] theorem mux_known (s : BitVec 1) (a b : BitVec w) :
    mux (known s) (known a) (known b) = known (if s = 1 then a else b) := by
  rw [apply_ite known]
  rfl

@[simp] theorem bin_known (op : Binary) (a b : BitVec w) :
    bin op (known a) (known b) = known (op.apply a b) := by
  cases op <;> simp [bin, known, band, bor, bxor, zeros, ones, Binary.apply,
    BitVec.zero_shiftLeft, BitVec.zero_ushiftRight]

@[simp] theorem cmp_known (op : Cmp) (a b : BitVec w) :
    cmp op (known a) (known b) = known (op.apply a b) := by
  simp [known, cmp]

@[simp] theorem cat_known (a : BitVec m) (b : BitVec n) :
    cat (known a) (known b) = known (a ++ b) := by
  simp [known, cat]

@[simp] theorem slice_known (a : BitVec m) (lo n : Nat) (ok : lo+n ≤ m) :
    slice lo n (known a) = known (a.extractLsb' lo n) := by
  simp [known, slice, ok, BitVec.extractLsb'_zero]

@[simp] theorem zext_known (a : BitVec m) (n : Nat) :
    zext n (known a) = known (a.zeroExtend n) := by
  simp [known, zext]

@[simp] theorem sext_known (a : BitVec m) (n : Nat) :
    sext n (known a) = known (a.signExtend n) := by
  simp [known, sext]
  ext i
  simp [BitVec.getElem_signExtend]

theorem slice_bit (a : Word m) (lo n : Nat) (i : Fin n) :
    (slice lo n a).bit i =
      if h : lo + i.val < m then a.bit ⟨lo + i.val, h⟩ else .x := by
  by_cases valid : lo + n ≤ m
  · have inside : lo + i.val < m := by omega
    simp [slice, bit, valid, inside, BitVec.getLsbD_eq_getElem]
  · by_cases inside : lo + i.val < m
    · simp [slice, bit, valid, inside, BitVec.getLsbD_eq_getElem]
    · simp [slice, bit, valid, inside, BitVec.getLsbD_of_ge _ _ (Nat.le_of_not_gt inside), Bit.decode]

end Word

abbrev Env4 := (w : Nat) → Nat → Word w

def liftEnv (env : Env) : Env4 := fun w i => Word.known (env w i)

def eval (e : Expr w) (env : Env4) : Word w :=
  match e with
  | .input i => env _ i
  | .lit v => Word.known v
  | .inv a => Word.inv (eval a env)
  | .bin op a b => Word.bin op (eval a env) (eval b env)
  | .mux s a b => Word.mux (eval s env) (eval a env) (eval b env)
  | .cat hi lo => Word.cat (eval hi env) (eval lo env)
  | .slice i a => Word.slice i _ (eval a env)
  | .cmp op a b => Word.cmp op (eval a env) (eval b env)
  | .zext a => Word.zext _ (eval a env)
  | .sext a => Word.sext _ (eval a env)

/-- Two-state extraction pads with zero. The four-state evaluator pads
    out-of-range bits with X, so a range premise is necessary. -/
def InRange (e : Expr w) : Prop :=
  match e with
  | .input _ | .lit _ => True
  | .inv a | .zext a | .sext a => InRange a
  | .bin _ a b | .cat a b | .cmp _ a b => InRange a ∧ InRange b
  | .mux s a b => InRange s ∧ InRange a ∧ InRange b
  | @Expr.slice n k lo a => lo + k ≤ n ∧ InRange a

theorem eval_known (e : Expr w) (env : Env) (h : InRange e) :
    eval e (liftEnv env) = Word.known (e.eval env) := by
  induction e <;> simp_all [eval, liftEnv, Expr.eval, InRange]

theorem compiled_known (e : Expr w) (env : Env) (h : InRange e) :
    eval e (liftEnv env) = Word.known (execute e env) := by
  rw [correct, eval_known e env h]

namespace NBA

variable {A V W : Type} [DecidableEq A]

abbrev Store (A V : Type) := A → V

/-- One potentially disabled assignment. Both the dynamic destination and the
    RHS are evaluated from the same pre-state. -/
abbrev Write (A V : Type) := Store A V → Option (A × V)

def update (out : Store A V) : Option (A × V) → Store A V
  | none => out
  | some (a, v) => fun q => if q = a then v else out q

/-- Evaluate on one snapshot and commit in source order. -/
def executeFrom (old initial : Store A V) (ws : List (Write A V)) : Store A V :=
  ws.foldl (fun out f => update out (f old)) initial

def commit (old : Store A V) (ws : List (Write A V)) : Store A V :=
  executeFrom old old ws

/-- Independent characterization by the last enabled writer at one address. -/
def lastAt (old : Store A V) (q : A) : List (Write A V) → Option V
  | [] => none
  | f :: ws =>
    match lastAt old q ws with
    | some v => some v
    | none =>
      match f old with
      | some (a,v) => if q = a then some v else none
      | none => none

theorem last_writer (old out : Store A V) (ws : List (Write A V)) (q : A) :
    executeFrom old out ws q = (lastAt old q ws).getD (out q) := by
  induction ws generalizing out with
  | nil => rfl
  | cons f ws ih =>
    change executeFrom old (update out (f old)) ws q = _
    rw [ih, lastAt]
    cases lastAt old q ws with
    | some => rfl
    | none =>
      cases f old with
      | none => rfl
      | some pair =>
        rcases pair with ⟨a,v⟩
        by_cases h : q = a <;> simp [update, h]

theorem append (old out : Store A V) (xs ys : List (Write A V)) :
    executeFrom old out (xs ++ ys) = executeFrom old (executeFrom old out xs) ys := by
  simp [executeFrom]

/-- Disjoint enabled writes from separate blocks can be scheduled in either
    order, provided both blocks evaluate against the same snapshot. -/
theorem disjoint_comm (old : Store A V) (xs ys : List (Write A V))
    (disjoint : ∀ q, lastAt old q xs = none ∨ lastAt old q ys = none) :
    commit old (xs ++ ys) = commit old (ys ++ xs) := by
  funext q
  rw [commit, commit, append, append]
  simp only [last_writer]
  rcases disjoint q with h | h <;> simp [h]

/-- The two schedules agree on disable decisions, dynamic addresses, and
    every emitted value under the embedding. -/
def Corresponds (lift : V → W) (x : Write A V) (y : Write A W) : Prop :=
  ∀ old, y (lift ∘ old) = (x old).map (fun p => (p.1, lift p.2))

inductive Aligned (lift : V → W) : List (Write A V) → List (Write A W) → Prop
  | nil : Aligned lift [] []
  | cons {x y xs ys} : Corresponds lift x y → Aligned lift xs ys →
      Aligned lift (x :: xs) (y :: ys)

theorem execute_lift (lift : V → W) (old out : Store A V)
    {xs : List (Write A V)} {ys : List (Write A W)}
    (rel : Aligned lift xs ys) :
    executeFrom (lift ∘ old) (lift ∘ out) ys = lift ∘ executeFrom old out xs := by
  induction rel generalizing out with
  | nil => rfl
  | @cons x y xs ys same _ ih =>
    have one : update (lift ∘ out) (y (lift ∘ old)) = lift ∘ update out (x old) := by
      rw [same old]
      funext q
      cases x old with
      | none => rfl
      | some pair =>
        obtain ⟨a,v⟩ := pair
        by_cases h : q = a <;> simp [update, h]
    change executeFrom (lift ∘ old) (update (lift ∘ out) (y (lift ∘ old))) ys =
      lift ∘ executeFrom old (update out (x old)) xs
    rw [one]
    exact ih _

theorem commit_known (old : Store A (BitVec w))
    {xs : List (Write A (BitVec w))} {ys : List (Write A (Word w))}
    (rel : Aligned Word.known xs ys) :
    commit (Word.known ∘ old) ys = Word.known ∘ commit old xs :=
  execute_lift Word.known old old rel

/-- Simultaneous register exchange, including values containing X/Z. -/
theorem swap (old : Store A V) (a b : A) (hab : a ≠ b) :
    let t := commit old [fun s => some (a, s b), fun s => some (b, s a)]
    t a = old b ∧ t b = old a := by
  simp [commit, executeFrom, update, hab]

end NBA


theorem valid_inRange {d : Scope} (x : Expr w) (h : x.valid d) : InRange x := by
  induction x <;> simp_all [Expr.valid, InRange]

private theorem checked_gates {gs : List Binding} {d e : Scope}
    (h : checkGates d gs = some e) : ∀ g ∈ gs, InRange g.rhs := by
  induction gs generalizing d with
  | nil => simp
  | cons g gs ih =>
    change (checkGate d g).bind (fun m => checkGates m gs) = some e at h
    obtain ⟨_, first, tail⟩ := Option.bind_eq_some_iff.mp h
    unfold checkGate at first
    split at first
    · next valid =>
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact valid_inRange _ valid
      · exact ih tail _ mem
    · contradiction

def RangeSafe (n : Netlist) : Prop :=
  (∀ g ∈ n.gates, InRange g.rhs) ∧
  (∀ r ∈ n.next, InRange r.rhs) ∧
  (∀ o ∈ n.outputs, InRange o.rhs)

theorem checked_range (n : Netlist) {ports : List (Nat × Nat)}
    (ok : n.valid ports) : RangeSafe n := by
  obtain ⟨_, success⟩ := Option.isSome_iff_exists.mp ok
  simp only [Netlist.validate, bind, Option.bind_eq_some_iff] at success
  obtain ⟨_, _, _, _, _, dg, final⟩ := success
  split at final
  · next good =>
    simp only [Bool.and_eq_true, List.all_eq_true] at good
    exact ⟨checked_gates dg, fun r hr => valid_inRange _ (good.1 r hr),
      fun o ho => valid_inRange _ (good.2 o ho)⟩
  · contradiction

def put (base : Env4) (b : Binding) (v : Word b.width) : Env4 :=
  fun w i => if (b.width,b.id) = (w,i) then
    ⟨BitVec.ofNat w v.data.toNat, BitVec.ofNat w v.mask.toNat⟩ else base w i

theorem put_known (base : Env) (b : Binding) (v : BitVec b.width) :
    put (liftEnv base) b (Word.known v) = liftEnv (write base b.width b.id v.toNat) := by
  funext w i
  simp only [put, liftEnv, write, Word.known]
  split <;> simp

/-- Gate reads use the accumulating environment. Register updates and output
    samples instead capture a frozen environment outside this fold. -/
def load (bs : List Binding) (base : Env4) (value : Env4 → (b : Binding) → Word b.width) : Env4 :=
  bs.foldl (fun acc b => put acc b (value acc b)) base

private theorem load_known (bs : List Binding) (base : Env)
    (value : Env4 → (b : Binding) → Word b.width) (read : Env → Port → Nat)
    (ok : ∀ b ∈ bs, ∀ env : Env, ∃ x : BitVec b.width,
      value (liftEnv env) b = Word.known x ∧ read env b.source = x.toNat) :
    load bs (liftEnv base) value = liftEnv (install (bs.map Binding.source) base read) := by
  induction bs generalizing base with
  | nil => rfl
  | cons b bs ih =>
    change load bs (put (liftEnv base) b (value (liftEnv base) b)) value =
      liftEnv (install (bs.map Binding.source)
        (write base b.width b.id (read base b.source)) read)
    obtain ⟨x, hv, hr⟩ := ok b (by simp) base
    rw [hv, hr, put_known]
    exact ih _ (fun y hy => ok y (by simp [hy]))

def wires (n : Netlist) (s u : Env4) : Env4 :=
  let start := load n.next u (fun _ r => s r.width r.id)
  load n.gates start (fun env g => eval g.rhs env)

def bank (bs : List Binding) (env : Env4) : Env4 :=
  load bs (liftEnv zeros) (fun _ b => eval b.rhs env)

def tick (n : Netlist) (s u : Env4) : Env4 × Env4 :=
  let env := wires n s u
  (bank n.next env, bank n.outputs env)

theorem wires_known (n : Netlist) (s u : Env) (h : RangeSafe n) :
    wires n (liftEnv s) (liftEnv u) = liftEnv (n.source.wires install s u) := by
  unfold wires Program.wires Netlist.source
  have seed := load_known n.next u (fun _ r => liftEnv s r.width r.id)
    (fun _ r => (s r.width r.id).toNat) (fun b _ _ => ⟨s b.width b.id, rfl, rfl⟩)
  rw [seed]
  exact load_known _ _ _ _ (fun b hb env => ⟨_, eval_known _ env (h.1 b hb), rfl⟩)

theorem bank_known (bs : List Binding) (env : Env) (h : ∀ b ∈ bs, InRange b.rhs) :
    bank bs (liftEnv env) = liftEnv (install (bs.map Binding.source) zeros (fun _ b => b.read env)) :=
  load_known _ _ _ _ (fun b hb _ => ⟨_, eval_known _ env (h b hb), rfl⟩)

theorem tick_known (n : Netlist) (s u : Env) (h : RangeSafe n) :
    tick n (liftEnv s) (liftEnv u) =
      (liftEnv (n.compiledStep s u), liftEnv (n.compiledObserve s u)) := by
  rw [tick, wires_known n s u h, Netlist.step_correct, Netlist.observe_correct]
  exact Prod.ext (bank_known _ _ h.2.1) (bank_known _ _ h.2.2)

def stateAt (n : Netlist) (s : Env4) (u : Nat → Env4) : Nat → Env4
  | 0 => s
  | k+1 => (tick n (stateAt n s u k) (u k)).1

/-- All clocks, all known initial states and input streams. The premise is
    exactly the executable netlist validator, including all part-select bounds. -/
theorem trace_known (n : Netlist) {ports : List (Nat × Nat)} (ok : n.valid ports)
    (s : Env) (u : Nat → Env) (k : Nat) :
    stateAt n (liftEnv s) (liftEnv ∘ u) k = liftEnv (n.compiledStateAt s u k) ∧
    (tick n (stateAt n (liftEnv s) (liftEnv ∘ u) k) (liftEnv (u k))).2 =
      liftEnv (n.compiledObserve (n.compiledStateAt s u k) (u k)) := by
  have h := checked_range n ok
  have states : stateAt n (liftEnv s) (liftEnv ∘ u) k = liftEnv (n.compiledStateAt s u k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [stateAt, Netlist.compiledStateAt, ih, Function.comp_apply, tick_known _ _ _ h]
  exact ⟨states, by rw [states, tick_known _ _ _ h]⟩

end Verilog2Lean.Logic
