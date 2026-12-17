import Verilog2Lean.Netlist

/-!
A separate, executable well-formedness check for generated netlists.
The independence theorem proves that arbitrary values outside the declared
ports cannot affect any sample or state update of an accepted netlist.
-/

namespace Verilog2Lean.Circuit

/-- IDs are unique globally. Each ID has exactly one declared width. -/
abbrev Scope := Std.HashMap Nat Nat

def Expr.valid (e : Expr w) (scope : Scope) : Bool :=
  match e with
  | .input i => decide (0 < w) && scope[i]? == some w
  | .lit _ => decide (0 < w)
  | .inv x => x.valid scope
  | .bin _ x y => x.valid scope && y.valid scope
  | .mux s t f => s.valid scope && t.valid scope && f.valid scope
  | .cat hi lo => hi.valid scope && lo.valid scope
  | @Expr.slice m _ i x => decide (0 < w) && decide (i + w ≤ m) && x.valid scope
  | .cmp _ x y => x.valid scope && y.valid scope
  | .zext x => decide (0 < w) && x.valid scope
  | .sext x => decide (0 < w) && x.valid scope

def Agrees (d : Scope) (a b : Env) : Prop :=
  ∀ w i, d[i]? = some w → a w i = b w i

theorem Expr.independent (e : Expr w) {d : Scope} {a b : Env}
    (ok : e.valid d) (eq : Agrees d a b) : e.eval a = e.eval b := by
  induction e <;> simp only [valid, eval, Bool.and_eq_true, beq_iff_eq] at *
  case input => exact eq _ _ ok.2
  all_goals simp_all

def extend (d : Scope) (port : Nat × Nat) : Option Scope :=
  if port.1 = 0 ∨ d.contains port.2 then none else some (d.insert port.2 port.1)

def declareAll (d : Scope) (ports : List (Nat × Nat)) : Option Scope :=
  ports.foldlM extend d

def Binding.port (b : Binding) : Nat × Nat := (b.width, b.id)

def checkGate (d : Scope) (b : Binding) : Option Scope :=
  if b.rhs.valid d then extend d b.port else none

def checkGates (d : Scope) (gates : List Binding) : Option Scope :=
  gates.foldlM checkGate d

/-- Input pairs are (width, id). Do not list the state ports here.
All outputs sample the same wires, so an output cannot read an earlier output. -/
def Netlist.validate (n : Netlist) (inputs : List (Nat × Nat)) : Option Scope := do
  let i ← declareAll ∅ inputs
  let r ← declareAll i (n.next.map Binding.port)
  let g ← checkGates r n.gates
  if n.next.all (fun b => b.rhs.valid g) && n.outputs.all (fun b => b.rhs.valid g) then
    declareAll g (n.outputs.map Binding.port)
  else none

def Netlist.valid (n : Netlist) (inputs : List (Nat × Nat)) : Bool :=
  (n.validate inputs).isSome

private theorem extended {d d' : Scope} {p : Nat × Nat}
    (ok : extend d p = some d') : d' = d.insert p.2 p.1 := by
  unfold extend at ok
  split at ok <;> simp_all

private theorem input_agreement {d d' : Scope} {a b : Env}
    (ports : List (Nat × Nat)) (ok : declareAll d ports = some d')
    (base : Agrees d a b) (eq : ∀ p ∈ ports, a p.1 p.2 = b p.1 p.2) : Agrees d' a b := by
  induction ports generalizing d with
  | nil => cases ok; exact base
  | cons p ps ih =>
    change (extend d p).bind (fun m => declareAll m ps) = some d' at ok
    rw [Option.bind_eq_some_iff] at ok
    obtain ⟨mid, h, tail⟩ := ok
    apply ih tail _ (fun q hq => eq q (by simp [hq]))
    rw [extended h]
    intro w i found
    rw [Std.HashMap.getElem?_insert] at found
    split at found
    · next hid =>
        have hi : p.2 = i := by simpa using hid
        cases found
        rw [← hi]
        exact eq p (by simp)
    · exact base _ _ found

private theorem write_agreement {d d' : Scope} {a b : Env} (p : Nat × Nat) (v : Nat)
    (ok : extend d p = some d') (base : Agrees d a b) :
    Agrees d' (write a p.1 p.2 v) (write b p.1 p.2 v) := by
  rw [extended ok]
  intro w i found
  rw [Std.HashMap.getElem?_insert] at found
  split at found
  · next hid =>
      have hi : p.2 = i := by simpa using hid
      cases found
      simp [write, hi]
  · unfold write
    rw [base _ _ found]

private def seed (rs : List Binding) (s env : Env) : Env :=
  install (rs.map Binding.source) env (fun _ r => (s r.width r.id).toNat)

private theorem seed_agreement {d d' : Scope} {a b s t : Env}
    (rs : List Binding) (ok : declareAll d (rs.map Binding.port) = some d')
    (base : Agrees d a b) (eq : ∀ r ∈ rs, s r.width r.id = t r.width r.id) :
    Agrees d' (seed rs s a) (seed rs t b) := by
  induction rs generalizing d a b with
  | nil => cases ok; exact base
  | cons r rs ih =>
    change (extend d r.port).bind (fun m => declareAll m (rs.map Binding.port)) = some d' at ok
    obtain ⟨mid, h, tail⟩ := Option.bind_eq_some_iff.mp ok
    change Agrees d'
      (seed rs s (write a r.width r.id (s r.width r.id).toNat))
      (seed rs t (write b r.width r.id (t r.width r.id).toNat))
    rw [eq r (by simp)]
    exact ih tail (write_agreement r.port _ h base) (fun q hq => eq q (by simp [hq]))

private def gatesOf (gs : List Binding) (env : Env) : Env :=
  install (gs.map Binding.source) env (fun wires g => g.read wires)

private theorem gates_agreement {d d' : Scope} {a b : Env}
    (gs : List Binding) (ok : checkGates d gs = some d') (base : Agrees d a b) :
    Agrees d' (gatesOf gs a) (gatesOf gs b) := by
  induction gs generalizing d a b with
  | nil => cases ok; exact base
  | cons g gs ih =>
    change (checkGate d g).bind (fun m => checkGates m gs) = some d' at ok
    obtain ⟨mid, h, tail⟩ := Option.bind_eq_some_iff.mp ok
    unfold checkGate at h
    split at h
    · next valid =>
        change Agrees d'
          (gatesOf gs (write a g.width g.id (g.rhs.eval a).toNat))
          (gatesOf gs (write b g.width g.id (g.rhs.eval b).toNat))
        rw [g.rhs.independent valid base]
        exact ih tail (write_agreement g.port _ h base)
    · contradiction

private def readBank (rs : List Binding) (wires base : Env) : Env :=
  install (rs.map Binding.source) base (fun _ r => r.read wires)

private theorem bank_agreement {d : Scope} {a b : Env}
    (rs : List Binding) (base : Env) (ok : rs.all fun r => r.rhs.valid d)
    (eq : Agrees d a b) : readBank rs a base = readBank rs b base := by
  induction rs generalizing base with
  | nil => rfl
  | cons r rs ih =>
    rw [List.all_cons, Bool.and_eq_true] at ok
    change readBank rs a (write base r.width r.id (r.rhs.eval a).toNat) =
      readBank rs b (write base r.width r.id (r.rhs.eval b).toNat)
    rw [r.rhs.independent ok.1 eq]
    exact ih _ ok.2

/-- An accepted netlist depends only on the declared input and state ports.
Even malicious values on any other (width,id) pair cannot affect its results. -/
theorem Netlist.independent (n : Netlist) {ports : List (Nat × Nat)}
    (ok : n.valid ports) {a b s t : Env}
    (inputs : ∀ p ∈ ports, a p.1 p.2 = b p.1 p.2)
    (regs : ∀ r ∈ n.next, s r.width r.id = t r.width r.id) :
    n.step s a = n.step t b ∧ n.observe s a = n.observe t b := by
  obtain ⟨out, success⟩ := Option.isSome_iff_exists.mp ok
  simp only [validate, bind, Option.bind_eq_some_iff] at success
  obtain ⟨d, di, e, dr, f, dg, final⟩ := success
  split at final
  · next good =>
      have base := input_agreement _ di (a := a) (b := b)
        (by intro w i hi; simp at hi) inputs
      have initial := seed_agreement _ dr base regs
      have wires := gates_agreement _ dg initial
      simp only [Bool.and_eq_true] at good
      have both := good
      exact ⟨bank_agreement n.next zeros both.1 wires,
        bank_agreement n.outputs zeros both.2 wires⟩
  · contradiction

end Verilog2Lean.Circuit
