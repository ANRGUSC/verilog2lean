import Verilog2Lean.Netlist

/-!
Single-clock, two-state, full-vector nonblocking assignments. The source
interpreter queues concrete events during one active region. The compiler
builds one mux expression per target, with no queue at run time.
-/
namespace Verilog2Lean.NBA
open Circuit

structure Wire where
  width : Nat
  id : Nat
  deriving DecidableEq, Repr

/-- All operands have an explicit width. No implicit casts. -/
inductive Term : Nat → Type where
  | ref {n} (id : Nat) : Term n
  | lit {n} (x : BitVec n) : Term n
  | inv {n} (a : Term n) : Term n
  | add {n} (a b : Term n) : Term n
  | sub {n} (a b : Term n) : Term n
  | mul {n} (a b : Term n) : Term n
  | band {n} (a b : Term n) : Term n
  | bor {n} (a b : Term n) : Term n
  | xor {n} (a b : Term n) : Term n
  | eq {n} (a b : Term n) : Term 1
  | lt {n} (a b : Term n) : Term 1
  | ite {n} (c : Term 1) (a b : Term n) : Term n

def Term.read (ρ : Env) (e : Term n) : BitVec n :=
  match e with
  | .ref i => ρ _ i
  | .lit x => x
  | .inv a => ~~~(read ρ a)
  | .add a b => read ρ a + read ρ b
  | .sub a b => read ρ a - read ρ b
  | .mul a b => read ρ a * read ρ b
  | .band a b => read ρ a &&& read ρ b
  | .bor a b => read ρ a ||| read ρ b
  | .xor a b => read ρ a ^^^ read ρ b
  | .eq a b => BitVec.ofBool (read ρ a == read ρ b)
  | .lt a b => BitVec.ofBool ((read ρ a).ult (read ρ b))
  | .ite c a b => if read ρ c = 1 then read ρ a else read ρ b

def Term.lower (e : Term n) : Expr n :=
  match e with
  | .ref i => .input i
  | .lit x => .lit x
  | .inv a => .inv a.lower
  | .add a b => .bin .add a.lower b.lower
  | .sub a b => .bin .sub a.lower b.lower
  | .mul a b => .bin .mul a.lower b.lower
  | .band a b => .bin .and a.lower b.lower
  | .bor a b => .bin .or a.lower b.lower
  | .xor a b => .bin .xor a.lower b.lower
  | .eq a b => .cmp .eq a.lower b.lower
  | .lt a b => .cmp .ult a.lower b.lower
  | .ite c a b => .mux c.lower a.lower b.lower

@[simp] theorem Term.lower_correct (e : Term n) (ρ : Env) :
    e.lower.eval ρ = e.read ρ := by
  induction e <;> simp_all [Term.lower, Term.read, Expr.eval, Binary.apply, Cmp.apply]

inductive Stmt where
  | skip
  | send (dst : Wire) (value : Term dst.width)
  | seq (first second : Stmt)
  | branch (test : Term 1) (yes no : Stmt)

structure Process where
  regs : List Wire
  body : Stmt
  outputBase : Nat

/-- Evaluate both guards and RHSs before the first queued update commits. -/
def schedule (ρ : Env) : Stmt → List (Wire × Nat)
  | .skip => []
  | .send k value => [(k, (value.read ρ).toNat)]
  | .seq a b => schedule ρ a ++ schedule ρ b
  | .branch t a b => if t.read ρ = 1 then schedule ρ a else schedule ρ b

def commit (events : List (Wire × Nat)) (k : Wire) (old : Nat) : Nat :=
  events.foldl (fun x e => if e.1 = k then e.2 else x) old

/-- A previous assignment affects the fallback for the same target, never
the value read by a later assignment. -/
def synth (k : Wire) (old : Expr k.width) : Stmt → Expr k.width
  | .skip => old
  | .send dst value => if h : dst = k then h ▸ value.lower else old
  | .seq a b => synth k (synth k old a) b
  | .branch t a b => .mux t.lower (synth k old a) (synth k old b)

theorem synth_correct (s : Stmt) (ρ : Env) (k : Wire) (old : Expr k.width) :
    ((synth k old s).eval ρ).toNat =
      commit (schedule ρ s) k (old.eval ρ).toNat := by
  induction s generalizing old with
  | skip => rfl
  | send d value =>
    by_cases h : d = k
    · subst d
      simp [schedule, commit, synth]
    · simp [schedule, commit, synth, h]
  | seq a b ha hb =>
    rw [synth, hb, ha, schedule]
    simp [commit, List.foldl_append]
  | branch t a b ha hb =>
    simp only [synth, schedule, Expr.eval, Term.lower_correct]
    split <;> simp_all

/-- Override the specified coordinates of an environment. -/
def restrictTo (ks : List Wire) (values base : Env) : Env :=
  fun w i => if (⟨w,i⟩ : Wire) ∈ ks then values w i else base w i

def Process.step (p : Process) (q u : Env) : Env :=
  let ρ := restrictTo p.regs q u
  let events := schedule ρ p.body
  restrictTo p.regs (fun w i =>
    BitVec.ofNat w (commit events ⟨w,i⟩ (ρ w i).toNat)) zeros

/-- Output observations use a separate bank of identifiers after the ports. -/
def Process.pins (p : Process) : List Wire :=
  p.regs.map (fun k => ⟨k.width, k.id + p.outputBase⟩)

def Process.observe (p : Process) (q : Env) : Env :=
  restrictTo p.pins (fun w i => q w (i - p.outputBase)) zeros

theorem Process.observe_pin (p : Process) (q : Env) (k : Wire) (h : k ∈ p.regs) :
    p.observe q k.width (k.id + p.outputBase) = q k.width k.id := by
  have m : (⟨k.width, k.id + p.outputBase⟩ : Wire) ∈ p.pins :=
    List.mem_map.mpr ⟨k, h, rfl⟩
  simp [Process.observe, restrictTo, m]

def Process.stateAt (p : Process) (q : Env) (u : Nat → Env) : Nat → Env
  | 0 => q
  | n+1 => p.step (p.stateAt q u n) (u n)

def Process.lower (p : Process) : Netlist :=
  ⟨[], p.regs.map (fun k => ⟨k.width, k.id, synth k (.input k.id) p.body⟩),
    p.pins.map (fun k => ⟨k.width, k.id, .input (k.id - p.outputBase)⟩)⟩

private theorem install_projection (ks : List Wire) (rhs : (k : Wire) → Expr k.width)
    (base : Env) (f : Port → Nat) :
    install ((ks.map (fun k => Binding.mk k.width k.id (rhs k))).map Binding.source)
      base (fun _ r => f r) =
    restrictTo ks (fun w i => BitVec.ofNat w (f (Binding.source ⟨w,i,rhs ⟨w,i⟩⟩))) base := by
  induction ks generalizing base with
  | nil => funext w i; simp [restrictTo, install]
  | cons k ks ih =>
    rw [List.map_cons, List.map_cons, show ∀ (ps : List Port) (r : Port),
      install (r :: ps) base (fun _ z => f z) =
        install ps (write base r.width r.id (f r)) (fun _ z => f z) from fun _ _ => rfl,
      ih]
    funext w i
    by_cases h : (⟨w,i⟩ : Wire) = k
    · subst k
      simp [restrictTo, write, Binding.source]
    · obtain ⟨m,j⟩ := k
      simp [Wire.mk.injEq] at h
      have hn : ¬(w = m ∧ i = j) := fun ⟨hw,hi⟩ => h hw hi
      simp [restrictTo, write, Binding.source, hn, eq_comm]

theorem wires_correct (p : Process) (q u : Env) :
    p.lower.source.wires install q u = restrictTo p.regs q u := by
  unfold Program.wires Netlist.source Process.lower
  simp only [List.map_nil, show ∀ (b : Env) (f : Env → Port → Nat),
    install [] b f = b from fun _ _ => rfl]
  rw [install_projection]
  simp [Binding.source]

theorem step_correct (p : Process) (q u : Env) :
    p.lower.compiledStep q u = p.step q u := by
  rw [Netlist.step_correct, Netlist.step, Program.tick, wires_correct]
  simp only [Netlist.source, Process.lower]
  rw [install_projection]
  simp [Process.step, Binding.source, synth_correct, Expr.eval]

theorem observe_correct (p : Process) (q u : Env) :
    p.lower.compiledObserve q u = p.observe q := by
  rw [Netlist.observe_correct, Netlist.observe, Program.tick, wires_correct]
  simp only [Netlist.source, Process.lower]
  rw [install_projection]
  funext w i
  by_cases h : (⟨w,i⟩ : Wire) ∈ p.pins
  · have orig : (⟨w,i - p.outputBase⟩ : Wire) ∈ p.regs := by
      obtain ⟨k,hk,heq⟩ := List.mem_map.mp h
      cases k
      cases heq
      simpa using hk
    simp [Process.observe, restrictTo, Binding.source, Expr.eval, h, orig]
  · simp [Process.observe, restrictTo, h]

theorem state_correct (p : Process) (q : Env) (u : Nat → Env) (n : Nat) :
    p.lower.compiledStateAt q u n = p.stateAt q u n := by
  induction n with
  | zero => rfl
  | succ k ih => rw [Netlist.compiledStateAt, step_correct, ih, Process.stateAt]

theorem trace_correct (p : Process) (q : Env) (u : Nat → Env) (n : Nat) :
    p.lower.compiledObserve (p.lower.compiledStateAt q u n) (u n) =
      p.observe (p.stateAt q u n) := by
  rw [state_correct, observe_correct]

end Verilog2Lean.NBA
