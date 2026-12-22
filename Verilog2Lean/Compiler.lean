import Std.Data.HashMap.Lemmas

/-!
A two-state, width-indexed intermediate language and a verified stack compiler.
Each theorem is uniform in the widths and in the environment. The external
reader, elaborator, and construction of an expression are outside these proofs.
-/
namespace Verilog2Lean.Circuit

abbrev Env := (w : Nat) → Nat → BitVec w

/-- Division truncates toward zero and a remainder takes the dividend's sign.
The operators are total: a zero divisor gives quotient zero and remainder
equal to the dividend. HDL division by zero is unspecified, so the importer
guards every divisor that is not a nonzero constant with a fresh choice. -/
inductive Binary where
  | and | or | xor | add | sub | mul | shl | lshr | ashr
  | udiv | urem | sdiv | srem
  deriving DecidableEq, Repr

inductive Cmp where
  | eq | ult | ule | slt | sle
  deriving DecidableEq, Repr

def Binary.apply (op : Binary) (a b : BitVec w) : BitVec w :=
  match op with
  | .and  => a &&& b
  | .or   => a ||| b
  | .xor  => a ^^^ b
  | .add  => a + b
  | .sub  => a - b
  | .mul  => a * b
  | .shl  => a <<< b.toNat
  | .lshr => a >>> b.toNat
  | .ashr => a.sshiftRight b.toNat
  | .udiv => a.udiv b
  | .urem => a.umod b
  | .sdiv => a.sdiv b
  | .srem => a.srem b

/-- Lean's definition of a word shift first constructs a natural of up to
w + b.toNat bits. Avoid constructing it when all bits will be discarded.
Use this representation only for evaluation, retaining the standard term
for bit-blasting and symbolic proofs. -/
def Binary.fastApply (op : Binary) (a b : BitVec w) : BitVec w :=
  match op with
  | .and  => a &&& b
  | .or   => a ||| b
  | .xor  => a ^^^ b
  | .add  => a + b
  | .sub  => a - b
  | .mul  => a * b
  | .shl  => if w ≤ b.toNat then 0 else a <<< b.toNat
  | .lshr => a >>> b.toNat
  | .ashr => a.sshiftRight b.toNat
  | .udiv => a.udiv b
  | .urem => a.umod b
  | .sdiv => a.sdiv b
  | .srem => a.srem b

@[csimp] theorem Binary.apply_eq_fastApply : @Binary.apply = @Binary.fastApply := by
  funext w op a b
  cases op <;> try rfl
  simp only [Binary.apply, Binary.fastApply]
  split
  · exact BitVec.shiftLeft_eq_zero ‹w ≤ b.toNat›
  · rfl

def Cmp.apply (op : Cmp) (a b : BitVec w) : BitVec 1 :=
  BitVec.ofBool <| match op with
  | .eq  => a == b
  | .ult => a.ult b
  | .ule => a.ule b
  | .slt => a.slt b
  | .sle => a.sle b

/-- Widths, signed operations, and coercions are explicit after elaboration. -/
inductive Expr : Nat → Type where
  | input {w} (id : Nat) : Expr w
  | lit {w} (v : BitVec w) : Expr w
  | inv {w} (x : Expr w) : Expr w
  | bin {w} (op : Binary) (x y : Expr w) : Expr w
  | mux {w} (sel : Expr 1) (t e : Expr w) : Expr w
  | cat {m n} (hi : Expr m) (lo : Expr n) : Expr (m + n)
  | slice {m w} (lo : Nat) (x : Expr m) : Expr w
  | cmp {w} (op : Cmp) (x y : Expr w) : Expr 1
  | zext {m w} (x : Expr m) : Expr w
  | sext {m w} (x : Expr m) : Expr w

def Expr.eval (e : Expr w) (env : Env) : BitVec w :=
  match e with
  | .input id => env _ id
  | .lit v => v
  | .inv x => ~~~(x.eval env)
  | .bin op x y => op.apply (x.eval env) (y.eval env)
  | .mux sel t f => if sel.eval env = 1 then t.eval env else f.eval env
  | .cat hi lo => hi.eval env ++ lo.eval env
  | .slice i x => (x.eval env).extractLsb' i _
  | .cmp op x y => op.apply (x.eval env) (y.eval env)
  | .zext x => (x.eval env).zeroExtend _
  | .sext x => (x.eval env).signExtend _

/-- Map formal ports to expressions over an enclosing module's inputs. -/
abbrev Wiring := (w : Nat) → Nat → Expr w

def connect (ports : Wiring) (env : Env) : Env := fun w i => (ports w i).eval env

def Expr.plug (e : Expr w) (ports : Wiring) : Expr w :=
  match e with
  | .input id => ports _ id
  | .lit v => .lit v
  | .inv x => .inv (x.plug ports)
  | .bin op x y => .bin op (x.plug ports) (y.plug ports)
  | .mux s t f => .mux (s.plug ports) (t.plug ports) (f.plug ports)
  | .cat x y => .cat (x.plug ports) (y.plug ports)
  | .slice i x => .slice i (x.plug ports)
  | .cmp op x y => .cmp op (x.plug ports) (y.plug ports)
  | .zext x => .zext (x.plug ports)
  | .sext x => .sext (x.plug ports)

theorem eval_plug (e : Expr w) (ports : Wiring) (env : Env) :
    (e.plug ports).eval env = e.eval (connect ports env) := by
  induction e <;> simp_all [Expr.plug, Expr.eval, connect]

theorem plug_assoc (e : Expr w) (inner outer : Wiring) :
    (e.plug inner).plug outer = e.plug (fun w id => (inner w id).plug outer) := by
  induction e <;> simp_all [Expr.plug]

/-- A step of the optimization pass. Both branches of an unknown mux survive. -/
def foldMux (s : Expr 1) (t f : Expr w) : Expr w :=
  match s with
  | .lit bit => if bit = 1 then t else f
  | _ => .mux s t f

def foldInv (x : Expr w) : Expr w :=
  match x with
  | .lit a => .lit (~~~a)
  | .inv y => y
  | _ => .inv x

def foldBin (op : Binary) (x y : Expr w) : Expr w :=
  match x, y with
  | .lit a, .lit b => .lit (op.apply a b)
  | _, _ => .bin op x y

def foldCmp (op : Cmp) (x y : Expr w) : Expr 1 :=
  match x, y with
  | .lit a, .lit b => .lit (op.apply a b)
  | _, _ => .cmp op x y

def optimize (e : Expr w) : Expr w :=
  match e with
  | .input i => .input i
  | .lit v => .lit v
  | .inv x => foldInv (optimize x)
  | .bin op x y => foldBin op (optimize x) (optimize y)
  | .mux s t f => foldMux (optimize s) (optimize t) (optimize f)
  | .cat hi lo => .cat (optimize hi) (optimize lo)
  | .slice i x => .slice i (optimize x)
  | .cmp op x y => foldCmp op (optimize x) (optimize y)
  | .zext x => .zext (optimize x)
  | .sext x => .sext (optimize x)

@[simp] theorem eval_foldMux (s : Expr 1) (t f : Expr w) (env : Env) :
    (foldMux s t f).eval env = if s.eval env = 1 then t.eval env else f.eval env := by
  unfold foldMux
  split
  · split <;> simp_all [Expr.eval]
  · rfl

@[simp] theorem eval_foldInv (x : Expr w) (env : Env) :
    (foldInv x).eval env = ~~~(x.eval env) := by
  unfold foldInv
  split <;> simp [Expr.eval]

@[simp] theorem eval_foldBin (op : Binary) (x y : Expr w) (env : Env) :
    (foldBin op x y).eval env = op.apply (x.eval env) (y.eval env) := by
  unfold foldBin
  split <;> rfl

@[simp] theorem eval_foldCmp (op : Cmp) (x y : Expr w) (env : Env) :
    (foldCmp op x y).eval env = op.apply (x.eval env) (y.eval env) := by
  unfold foldCmp
  split <;> rfl

@[simp] theorem optimize_correct (e : Expr w) (env : Env) :
    (optimize e).eval env = e.eval env := by
  induction e <;> simp_all [optimize, Expr.eval]

/-- Instructions know the operand widths. Each stack slot holds a natural
number. The VM truncates on reads, and fails on stack underflow. -/
inductive Instr where
  | load (w id : Nat)
  | push (v : Nat)
  | inv (w : Nat)
  | bin (w : Nat) (op : Binary)
  | mux
  | cat (m n : Nat)
  | slice (m w i : Nat)
  | cmp (w : Nat) (op : Cmp)
  | zext (m w : Nat)
  | sext (m w : Nat)
  deriving DecidableEq, Repr

abbrev Code := List Instr
abbrev Stack := List Nat

def step (env : Env) : Instr → Stack → Option Stack
  | .load w i, s => some ((env w i).toNat :: s)
  | .push v, s => some (v :: s)
  | .inv w, a :: s => some ((~~~(BitVec.ofNat w a)).toNat :: s)
  | .bin w op, b :: a :: s =>
      some ((op.apply (BitVec.ofNat w a) (BitVec.ofNat w b)).toNat :: s)
  | .mux, f :: t :: b :: s =>
      some ((if BitVec.ofNat 1 b = 1 then t else f) :: s)
  | .cat m n, b :: a :: s => some ((BitVec.ofNat m a ++ BitVec.ofNat n b).toNat :: s)
  | .slice m w i, a :: s => some (((BitVec.ofNat m a).extractLsb' i w).toNat :: s)
  | .cmp w op, b :: a :: s =>
      some ((op.apply (BitVec.ofNat w a) (BitVec.ofNat w b)).toNat :: s)
  | .zext m w, a :: s => some (((BitVec.ofNat m a).zeroExtend w).toNat :: s)
  | .sext m w, a :: s => some (((BitVec.ofNat m a).signExtend w).toNat :: s)
  | _, _ => none

def run (env : Env) : Code → Stack → Option Stack
  | [], s => some s
  | i :: rest, s => (step env i s).bind (run env rest)

/-- Continuation-passing emission avoids repeated list concatenation. -/
def emit (e : Expr w) (k : Code) : Code :=
  match e with
  | .input i => .load w i :: k
  | .lit v => .push v.toNat :: k
  | .inv x => emit x (.inv w :: k)
  | .bin op x y => emit x (emit y (.bin w op :: k))
  | .mux s t f => emit s (emit t (emit f (.mux :: k)))
  | @Expr.cat m n hi lo => emit hi (emit lo (.cat m n :: k))
  | @Expr.slice m _ i x => emit x (.slice m w i :: k)
  | @Expr.cmp n op x y => emit x (emit y (.cmp n op :: k))
  | @Expr.zext m _ x => emit x (.zext m w :: k)
  | @Expr.sext m _ x => emit x (.sext m w :: k)

private theorem castRoundtrip (x : BitVec w) : BitVec.ofNat w x.toNat = x := by
  simp

/-- Strong simulation with an arbitrary continuation and arbitrary stack.
Consequently code from multiple independent ports composes on the VM. -/
theorem emit_correct (e : Expr w) (env : Env) (k : Code) (s : Stack) :
    run env (emit e k) s = run env k ((e.eval env).toNat :: s) := by
  induction e generalizing k s <;>
    simp_all only [emit, Expr.eval, run, step, Option.bind_some,
      castRoundtrip, apply_ite BitVec.toNat]

def compile (e : Expr w) : Code := emit (optimize e) []

theorem compile_correct (e : Expr w) (env : Env) (s : Stack) :
    run env (compile e) s = some ((e.eval env).toNat :: s) := by
  rw [compile, emit_correct, optimize_correct, run]

def evalCode (w : Nat) (env : Env) (code : Code) : Option (BitVec w) :=
  match run env code [] with
  | some [v] => some (BitVec.ofNat w v)
  | _ => none

theorem checked (e : Expr w) (env : Env) :
    evalCode w env (compile e) = some (e.eval env) := by
  simp [evalCode, compile_correct]

/-- The success proof is erased at runtime. There is no default output. -/
def execute (e : Expr w) (env : Env) : BitVec w :=
  (evalCode w env (compile e)).get (by simp [checked])

theorem correct (e : Expr w) (env : Env) : execute e env = e.eval env := by
  simp [execute, checked]

theorem correct_plug (e : Expr w) (ports : Wiring) (env : Env) :
    execute (e.plug ports) env = e.eval (connect ports env) := by
  rw [correct, eval_plug]

/-- Count tree occurrences. A reference to another DAG node counts once. -/
def Expr.nodes (e : Expr w) : Nat :=
  match e with
  | .input _ | .lit _ => 1
  | .inv x | .slice _ x | .zext x | .sext x => x.nodes + 1
  | .bin _ x y | .cmp _ x y | .cat x y => x.nodes + y.nodes + 1
  | .mux s t f => s.nodes + t.nodes + f.nodes + 1

theorem emit_length (e : Expr w) (k : Code) :
    (emit e k).length = e.nodes + k.length := by
  induction e generalizing k <;> simp_all only [emit, Expr.nodes, List.length_cons] <;> omega

private theorem inv_bound (x : Expr w) : (foldInv x).nodes ≤ x.nodes + 1 := by
  unfold foldInv
  split <;> simp [Expr.nodes] <;> omega

private theorem bin_bound (op : Binary) (x y : Expr w) :
    (foldBin op x y).nodes ≤ x.nodes + y.nodes + 1 := by
  unfold foldBin
  split <;> simp [Expr.nodes]

private theorem cmp_bound (op : Cmp) (x y : Expr w) :
    (foldCmp op x y).nodes ≤ x.nodes + y.nodes + 1 := by
  unfold foldCmp
  split <;> simp [Expr.nodes]

private theorem mux_bound (s : Expr 1) (t f : Expr w) :
    (foldMux s t f).nodes ≤ s.nodes + t.nodes + f.nodes + 1 := by
  unfold foldMux
  split
  · split <;> simp only [Expr.nodes] <;> omega
  · simp [Expr.nodes]

theorem optimize_nodes (e : Expr w) : (optimize e).nodes ≤ e.nodes := by
  induction e <;> simp only [optimize, Expr.nodes]
  all_goals first
    | omega
    | exact Nat.le_trans (inv_bound _) (by omega)
    | exact Nat.le_trans (bin_bound _ _ _) (by omega)
    | exact Nat.le_trans (cmp_bound _ _ _) (by omega)
    | exact Nat.le_trans (mux_bound _ _ _) (by omega)

/-- A bound on the number of primitive VM operations, not their bit cost. -/
theorem compile_length (e : Expr w) : (compile e).length ≤ e.nodes := by
  rw [compile, emit_length, List.length_nil, Nat.add_zero]
  exact optimize_nodes e

end Verilog2Lean.Circuit
