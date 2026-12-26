import Verilog2Lean.Compose
import Verilog2Lean.Queue

/-! # A translated circuit as a component

`Block` names the pins of a circuit that form its interfaces. `Block.comp` is the component
behind them. Two theorems tie it to the runs of the circuit itself: `Block.shown` and
`Block.behaves`. Both need `Block.proper`, a check of the circuit: no other input matters (so also
not the level of the clock), and no combinational path leads from the backward inputs to
the forward outputs, for example from `ready` to `valid`. -/

namespace Verilog2Lean.Compose
open Circuit Induct
open Sweep (run reads run_cons eval_reads results loaded step_eq)

/-! ## Which wires depend on which -/

/-- Wires that are fixed by the wires `known`, given as pairs of width and number. -/
def reach (known : List (Nat × Nat)) : List Binding → List (Nat × Nat)
  | [] => known
  | b :: bs => reach (if (reads b.rhs).all (known.contains ·) then (b.width, b.id) :: known
      else known.filter (· != (b.width, b.id))) bs

def Agree (known : List (Nat × Nat)) (a b : Env) : Prop := ∀ p ∈ known, a p.1 p.2 = b p.1 p.2

theorem reach_agree {known : List (Nat × Nat)} {a b : Env} (h : Agree known a b) (bs : List Binding) :
    Agree (reach known bs) (run bs a) (run bs b) := by
  induction bs generalizing known a b with
  | nil => exact h
  | cons x bs ih =>
    rw [run_cons, run_cons]
    refine ih ?_
    intro p hp
    by_cases e : (x.width, x.id) = p
    · by_cases ok : (reads x.rhs).all (known.contains ·) = true
      · have same : x.rhs.eval a = x.rhs.eval b := eval_reads _ fun q hq => by
          have := List.all_eq_true.mp ok q hq
          exact h q (by simpa using this)
        unfold write; rw [ite_eq_left e, ite_eq_left e, same]
      · rw [ite_eq_right ok, List.mem_filter] at hp
        simp [← e] at hp
    · unfold write; rw [ite_eq_right e, ite_eq_right e]
      refine h p ?_
      by_cases ok : (reads x.rhs).all (known.contains ·) = true
      · rw [ite_eq_left ok] at hp
        rcases List.mem_cons.mp hp with q | q
        · exact absurd q.symm e
        · exact q
      · rw [ite_eq_right ok, List.mem_filter] at hp
        exact hp.1

theorem run_append (a b : List Binding) (e : Env) : run (a ++ b) e = run b (run a e) := by
  induction a generalizing e with
  | nil => rfl
  | cons x a ih => rw [List.cons_append, run_cons, run_cons, ih]

/-! ## Pins -/

/-- The pins that carry a value of type `T`, how to read it from the wires and how to put it on them.
The pins are given as pairs of width and number. -/
structure Half (T : Type) where
  pins : List (Nat × Nat)
  get : Env → T
  put : T → Nat → Option Nat
  only : ∀ a i, (∀ p ∈ pins, p.2 ≠ i) → put a i = none
  gives : ∀ e, ∀ p ∈ pins, ∃ v, put (get e) p.2 = some v ∧ BitVec.ofNat p.1 v = e p.1 p.2
  total : ∀ a, ∀ p ∈ pins, ∃ v, put a p.2 = some v
  takes : ∀ a e, (∀ p ∈ pins, ∀ v, put a p.2 = some v → e p.1 p.2 = BitVec.ofNat p.1 v) → get e = a

theorem Half.same {T : Type} (h : Half T) {a b : Env} (e : Agree h.pins a b) : h.get a = h.get b := by
  refine h.takes _ _ fun p hp v hv => ?_
  obtain ⟨v', e', q⟩ := h.gives b p hp
  rw [hv] at e'; cases e'
  rw [q]; exact e p hp

theorem bit_bool (x : BitVec 1) : BitVec.ofNat 1 (x == 1).toNat = x := by
  have : ∀ x : BitVec 1, BitVec.ofNat 1 (x == 1).toNat = x := by decide
  exact this x

/-- One bit. -/
def Half.bit (i : Nat) : Half Bool where
  pins := [(1, i)]
  get e := e 1 i == 1
  put a j := if j = i then some a.toNat else none
  only a j h := by have := h _ (List.mem_singleton.mpr rfl); exact ite_eq_right (Ne.symm this)
  gives e p hp := by cases List.mem_singleton.mp hp; exact ⟨_, ite_eq_left rfl, bit_bool _⟩
  total a p hp := by cases List.mem_singleton.mp hp; exact ⟨_, ite_eq_left rfl⟩
  takes a e h := by rw [h _ (List.mem_singleton.mpr rfl) _ (ite_eq_left rfl)]; cases a <;> rfl

/-- A bit and a word. -/
def Half.word (w v d : Nat) (apart : v ≠ d) : Half (Bool × BitVec w) where
  pins := [(1, v), (w, d)]
  get e := (e 1 v == 1, e w d)
  put a j := if j = v then some a.1.toNat else if j = d then some a.2.toNat else none
  only a j h := by
    have a := h (1, v) (by simp); have b := h (w, d) (by simp)
    rw [ite_eq_right (Ne.symm a), ite_eq_right (Ne.symm b)]
  gives e p hp := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, ite_eq_left rfl, bit_bool _⟩
    · exact ⟨_, by rw [ite_eq_right apart.symm, ite_eq_left rfl], by simp⟩
  total a p hp := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact ⟨_, ite_eq_left rfl⟩
    · exact ⟨_, by rw [ite_eq_right apart.symm, ite_eq_left rfl]⟩
  takes a e h := by
    obtain ⟨x, y⟩ := a
    rw [h (1, v) (by simp) _ (ite_eq_left rfl), h (w, d) (by simp) y.toNat (by rw [ite_eq_right apart.symm, ite_eq_left rfl])]
    cases x <;> simp

def Half.both {S T : Type} (h : Half S) (k : Half T) (apart : ∀ p ∈ h.pins, ∀ q ∈ k.pins, p.2 ≠ q.2) : Half (S × T) where
  pins := h.pins ++ k.pins
  get e := (h.get e, k.get e)
  put a j := (h.put a.1 j).or (k.put a.2 j)
  only a j no := by
    rw [h.only _ _ fun p m => no p (List.mem_append_left _ m), k.only _ _ fun p m => no p (List.mem_append_right _ m)]; rfl
  gives e p hp := by
    rcases List.mem_append.mp hp with m | m
    · obtain ⟨v, a, b⟩ := h.gives e p m
      exact ⟨v, by simp only [a, Option.some_or], b⟩
    · obtain ⟨v, a, b⟩ := k.gives e p m
      exact ⟨v, by rw [h.only _ _ fun q n => apart q n p m]; exact a, b⟩
  total a p hp := by
    rcases List.mem_append.mp hp with m | m
    · obtain ⟨v, e⟩ := h.total a.1 p m
      exact ⟨v, by simp only [e, Option.some_or]⟩
    · obtain ⟨v, e⟩ := k.total a.2 p m
      exact ⟨v, by rw [h.only _ _ fun q n => apart q n p m]; exact e⟩
  takes a e ok := by
    refine Prod.ext (h.takes _ _ fun p m v hv => ok p (List.mem_append_left _ m) v (by simp only [hv, Option.some_or]))
      (k.takes _ _ fun p m v hv => ok p (List.mem_append_right _ m) v ?_)
    rw [h.only _ _ fun q n => apart q n p m]; exact hv

/-- The pins of an interface. -/
structure Plug (A : Iface) where
  fwd : Half A.fwd
  bwd : Half A.bwd

/-- `valid`, `data` and `ready` of a stream of words. -/
def Plug.stream (w valid data ready : Nat) (apart : valid ≠ data := by decide) : Plug (Stream (BitVec w)) :=
  ⟨.word w valid data apart, .bit ready⟩

def Plug.both {A B : Iface} (p : Plug A) (q : Plug B) (h : ∀ x ∈ p.fwd.pins, ∀ y ∈ q.fwd.pins, x.2 ≠ y.2 := by decide)
    (k : ∀ x ∈ p.bwd.pins, ∀ y ∈ q.bwd.pins, x.2 ≠ y.2 := by decide) : Plug (A ⊗ B) := ⟨.both p.fwd q.fwd h, .both p.bwd q.bwd k⟩

/-- The wires of the interface in every sample. -/
def Plug.wires {A : Iface} (p : Plug A) (v : Nat → Env) : Wires A := ⟨fun t => p.fwd.get (v t), fun t => p.bwd.get (v t)⟩

/-! ## Blocks -/

structure Block (A B : Iface) where
  design : Netlist
  /-- Number of the reset input, and the level at which it is active. -/
  reset : Nat
  high : Bool
  source : Plug A
  sink : Plug B

namespace Block
variable {A B : Iface} (k : Block A B)

/-- Inputs of the circuit. Without `b` the backward inputs are 0. -/
def env (g : Bool) (a : A.fwd) (b : Option B.bwd) : Env := fun w i => BitVec.ofNat w
  (if i = k.reset then (g == k.high).toNat else ((k.source.fwd.put a i).or (b.bind (k.sink.bwd.put · i))).getD 0)

/-- The component behind the pins. The clock and other inputs, if any, are 0. -/
def comp : Comp Bool A B where
  State := Env
  fwd s g a := k.sink.fwd.get (view k.design s (k.env g a none))
  bwd s g a b := k.source.bwd.get (view k.design s (k.env g a (some b)))
  step s g a b := k.design.compiledStep s (k.env g a (some b))

/-- Whether the reset is active in each sample. -/
def rst (v : Nat → Env) (t : Nat) : Bool := (v t 1 k.reset == 1) == k.high

def early : List (Nat × Nat) := (1, k.reset) :: k.source.fwd.pins
def pins : List (Nat × Nat) := k.early ++ k.sink.bwd.pins
def state : List (Nat × Nat) := k.design.next.map fun r => (r.width, r.id)
def logic : List Binding := k.design.gates ++ k.design.outputs

/-- The pins are different inputs. The registers and the outputs at the interfaces depend
on nothing else, and the forward outputs do not depend on the backward inputs. -/
def proper (lo : Nat) : Bool :=
  k.pins.all (fun p => decide (p.2 < lo) && k.state.all fun r => r.2 != p.2) && decide ((k.pins.map Prod.snd).Nodup) &&
  k.design.next.all (fun r => (reads r.rhs).all ((reach (k.pins ++ k.state) k.design.gates).contains ·)) &&
  (k.sink.fwd.pins ++ k.source.bwd.pins).all ((reach (k.pins ++ k.state) k.logic).contains ·) &&
  k.sink.fwd.pins.all ((reach (k.early ++ k.state) k.logic).contains ·)

variable {k} {lo top : Nat}

theorem view_agree {n : Netlist} {known : List (Nat × Nat)} {s u s' u' : Env}
    (hs : ∀ r ∈ n.next, s r.width r.id = s' r.width r.id) (hu : Agree known u u') :
    Agree (reach (known ++ n.next.map fun r => (r.width, r.id)) (n.gates ++ n.outputs)) (view n s u) (view n s' u') := by
  rw [view, view, ← run_append, ← run_append]
  refine reach_agree ?_ _
  intro p hp
  rw [ports, ports, loaded, loaded]
  by_cases h : ∃ r ∈ n.next, (r.width, r.id) = p
  · rw [ite_eq_left h, ite_eq_left h]
    obtain ⟨r, m, rfl⟩ := h; exact hs r m
  · rw [ite_eq_right h, ite_eq_right h]
    rcases List.mem_append.mp hp with m | m
    · exact hu p m
    · obtain ⟨r, m, e⟩ := List.mem_map.mp m
      exact absurd ⟨r, m, e⟩ h

theorem step_agree {n : Netlist} {known : List (Nat × Nat)} {s u u' : Env} (hu : Agree known u u')
    (ok : ∀ r ∈ n.next, ∀ p ∈ reads r.rhs, p ∈ reach (known ++ n.next.map fun r => (r.width, r.id)) n.gates) :
    n.compiledStep s u = n.compiledStep s u' := by
  have wires : Agree (reach (known ++ n.next.map fun r => (r.width, r.id)) n.gates) (run n.gates (ports n s u)) (run n.gates (ports n s u')) := by
    refine reach_agree ?_ _
    intro p hp
    rw [ports, ports, loaded, loaded]
    by_cases h : ∃ r ∈ n.next, (r.width, r.id) = p
    · rw [ite_eq_left h, ite_eq_left h]
    · rw [ite_eq_right h, ite_eq_right h]
      rcases List.mem_append.mp hp with m | m
      · exact hu p m
      · obtain ⟨r, m, e⟩ := List.mem_map.mp m
        exact absurd ⟨r, m, e⟩ h
  rw [Netlist.step_correct, Netlist.step_correct, step_eq, step_eq]
  have same : ∀ r ∈ n.next, r.rhs.eval (run n.gates (ports n s u)) = r.rhs.eval (run n.gates (ports n s u')) :=
    fun r m => eval_reads _ fun p hp => wires p (ok r m p hp)
  change results n.next (run n.gates (ports n s u)) = results n.next (run n.gates (ports n s u'))
  generalize run n.gates (ports n s u) = a at *
  generalize run n.gates (ports n s u') = b at *
  unfold results install
  generalize zeros = z
  revert z
  generalize n.next = l at same ⊢
  induction l with
  | nil => intro z; rfl
  | cons r l ih =>
    intro z
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    change List.foldl _ (write z r.width r.id (r.rhs.eval a).toNat) _ = List.foldl _ (write z r.width r.id (r.rhs.eval b).toNat) _
    rw [same r List.mem_cons_self]
    exact ih (fun q m => same q (List.mem_cons_of_mem _ m)) _

/-- The parts of `proper`. -/
structure Proper (k : Block A B) (lo : Nat) : Prop where
  low : ∀ p ∈ k.pins, p.2 < lo ∧ ∀ r ∈ k.design.next, r.id ≠ p.2
  apart : (k.pins.map Prod.snd).Nodup
  next : ∀ r ∈ k.design.next, ∀ p ∈ reads r.rhs, p ∈ reach (k.pins ++ k.state) k.design.gates
  shown : ∀ p ∈ k.sink.fwd.pins ++ k.source.bwd.pins, p ∈ reach (k.pins ++ k.state) k.logic
  forward : ∀ p ∈ k.sink.fwd.pins, p ∈ reach (k.early ++ k.state) k.logic

theorem proper_sound (h : k.proper lo = true) : Proper k lo := by
  simp only [proper, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, bne_iff_ne, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  exact ⟨fun p m => ⟨(a p m).1, fun r mr => (a p m).2 _ (List.mem_map_of_mem mr)⟩, b, c, d, e⟩

theorem env_reset (g : Bool) (a : A.fwd) (b : Option B.bwd) : k.env g a b 1 k.reset = BitVec.ofNat 1 (g == k.high).toNat := by
  rw [env, ite_eq_left rfl]

theorem env_source (ok : Proper k lo) (g : Bool) (a : A.fwd) (b : Option B.bwd) {p : Nat × Nat} (m : p ∈ k.source.fwd.pins)
    {v : Nat} (h : k.source.fwd.put a p.2 = some v) : k.env g a b p.1 p.2 = BitVec.ofNat p.1 v := by
  have := ok.apart
  simp only [pins, early, List.cons_append, List.map_cons, List.nodup_cons] at this
  rw [env, ite_eq_right, h]; rfl
  intro e
  exact this.1 (e ▸ List.mem_map_of_mem (List.mem_append_left _ m))

theorem env_sink (ok : Proper k lo) (g : Bool) (a : A.fwd) (b : B.bwd) {p : Nat × Nat} (m : p ∈ k.sink.bwd.pins)
    {v : Nat} (h : k.sink.bwd.put b p.2 = some v) : k.env g a (some b) p.1 p.2 = BitVec.ofNat p.1 v := by
  have := ok.apart
  simp only [pins, early, List.cons_append, List.map_cons, List.nodup_cons, List.map_append, List.nodup_append] at this
  rw [env, ite_eq_right, k.source.fwd.only]
  · change BitVec.ofNat p.1 ((k.sink.bwd.put b p.2).getD 0) = _
    rw [h]; rfl
  · intro q mq e
    exact this.2.2.2 q.2 (List.mem_map_of_mem mq) p.2 (List.mem_map_of_mem m) e
  · intro e
    exact this.1 (e ▸ List.mem_append_right _ (List.mem_map_of_mem m))

theorem view_pin (sh : shaped k.design lo top = true) (ok : Proper k lo) (s u : Env) {p : Nat × Nat} (m : p ∈ k.pins) :
    view k.design s u p.1 p.2 = u p.1 p.2 := view_input (shaped_sound sh) s u (ok.low p m).1 (ok.low p m).2

theorem source_pin {p : Nat × Nat} (m : p ∈ k.source.fwd.pins) : p ∈ k.pins :=
  List.mem_append_left _ (List.mem_cons_of_mem _ m)
theorem sink_pin {p : Nat × Nat} (m : p ∈ k.sink.bwd.pins) : p ∈ k.pins := List.mem_append_right _ m
theorem reset_pin : (1, k.reset) ∈ k.pins := List.mem_append_left _ List.mem_cons_self

/-- Every run of the component is one of the circuit, read at the pins. -/
theorem shown (sh : shaped k.design lo top = true) (ok : k.proper lo = true) {s₀ : Env} {g : Nat → Bool} {x : Wires A} {y : Wires B}
    (h : k.comp.From s₀ g x y) : ∃ u, g = k.rst (trace k.design s₀ u) ∧ x = k.source.wires (trace k.design s₀ u) ∧
      y = k.sink.wires (trace k.design s₀ u) := by
  have ok := proper_sound ok
  obtain ⟨s, e, r⟩ := h
  change Nat → Env at s
  change s 0 = s₀ at e
  subst e
  let u := fun t => k.env (g t) (x.fwd t) (some (y.bwd t))
  have st : ∀ t, k.design.compiledStateAt (s 0) u t = s t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => exact (congrArg (k.design.compiledStep · (u t)) ih).trans (r.next t).symm
  have tr : ∀ t, trace k.design (s 0) u t = view k.design (s t) (u t) := fun t => congrArg (view k.design · (u t)) (st t)
  have hxf : ∀ t, k.source.fwd.get (view k.design (s t) (u t)) = x.fwd t := fun t =>
    k.source.fwd.takes _ _ fun p m v hv => by rw [view_pin sh ok _ _ (source_pin m)]; exact env_source ok _ _ _ m hv
  have hyb : ∀ t, k.sink.bwd.get (view k.design (s t) (u t)) = y.bwd t := fun t =>
    k.sink.bwd.takes _ _ fun p m v hv => by rw [view_pin sh ok _ _ (sink_pin m)]; exact env_sink ok _ _ _ m hv
  have hyf : ∀ t, k.sink.fwd.get (view k.design (s t) (u t)) = y.fwd t := fun t => by
    rw [r.fwd]
    refine k.sink.fwd.same fun p m => view_agree (known := k.early) (fun _ _ => rfl) ?_ p (ok.forward p m)
    intro q mq
    rcases List.mem_cons.mp mq with rfl | mq
    · exact (env_reset _ _ _).trans (env_reset _ _ _).symm
    · obtain ⟨v, hv⟩ := k.source.fwd.total (x.fwd t) q mq
      exact (env_source ok _ _ _ mq hv).trans (env_source ok _ _ _ mq hv).symm
  refine ⟨u, ?_, ?_, ?_⟩
  · funext t
    have e := (view_pin sh ok (s t) (u t) reset_pin).trans (env_reset (g t) (x.fwd t) (some (y.bwd t)))
    rw [rst, tr]
    change _ = ((view k.design (s t) (u t) (1, k.reset).1 (1, k.reset).2 == 1) == k.high)
    rw [e]
    cases g t <;> cases k.high <;> rfl
  · obtain ⟨f, b⟩ := x
    exact congr (congrArg Wires.mk (funext fun t => by rw [tr]; exact (hxf t).symm)) (funext fun t => by rw [tr]; exact r.bwd t)
  · obtain ⟨f, b⟩ := y
    exact congr (congrArg Wires.mk (funext fun t => by rw [tr]; exact (hyf t).symm)) (funext fun t => by rw [tr]; exact (hyb t).symm)

/-- Every run of the circuit, read at the pins, is one of the component. -/
theorem behaves (sh : shaped k.design lo top = true) (ok : k.proper lo = true) (s : Env) (u : Nat → Env) :
    k.comp.From s (k.rst (trace k.design s u)) (k.source.wires (trace k.design s u)) (k.sink.wires (trace k.design s u)) := by
  have ok := proper_sound ok
  have pin : ∀ t (o : Bool), Agree (if o then k.pins else k.early) (u t) (k.env (k.rst (trace k.design s u) t)
      (k.source.fwd.get (trace k.design s u t)) (if o then some (k.sink.bwd.get (trace k.design s u t)) else none)) := by
    intro t o p hp
    have hp' : p ∈ k.pins := by cases o; exact List.mem_append_left _ hp; exact hp
    rw [← view_pin sh ok (k.design.compiledStateAt s u t) (u t) hp']
    change trace k.design s u t p.1 p.2 = _
    have low : p ∈ k.early → trace k.design s u t p.1 p.2 = k.env (k.rst (trace k.design s u) t)
      (k.source.fwd.get (trace k.design s u t)) (if o then some (k.sink.bwd.get (trace k.design s u t)) else none) p.1 p.2 := by
      intro hp
      rcases List.mem_cons.mp hp with rfl | m
      · refine Eq.trans ?_ (env_reset _ _ _).symm
        rw [rst]
        have : ∀ (x : BitVec 1) (h : Bool), x = BitVec.ofNat 1 (((x == 1) == h) == h).toNat := by decide
        exact this _ _
      · obtain ⟨v, a, b⟩ := k.source.fwd.gives (trace k.design s u t) p m
        rw [env_source ok _ _ _ m a, b]
    cases o with
    | false => exact low hp
    | true =>
      rcases List.mem_append.mp hp with m | m
      · exact low m
      · obtain ⟨v, a, b⟩ := k.sink.bwd.gives (trace k.design s u t) p m
        exact (b.symm.trans (env_sink ok _ _ _ m a).symm)
  refine ⟨k.design.compiledStateAt s u, rfl, ?_, ?_, ?_⟩
  · intro t
    exact k.sink.fwd.same fun p m => view_agree (known := k.early) (fun _ _ => rfl) (pin t false) p (ok.forward p m)
  · intro t
    exact k.source.bwd.same fun p m => view_agree (known := k.pins) (fun _ _ => rfl) (pin t true) p
      (ok.shown p (List.mem_append_right _ m))
  · intro t
    exact step_agree (known := k.pins) (pin t true) ok.next

/-- A contract about the circuit's runs is one about the component, and the other way round. -/
theorem meets_iff (sh : shaped k.design lo top = true) (ok : k.proper lo = true) {K : Contract Bool A B} :
    k.comp.Meets K ↔ ∀ s u, K (k.rst (trace k.design s u)) (k.source.wires (trace k.design s u)) (k.sink.wires (trace k.design s u)) := by
  constructor
  · exact fun h s u => h _ _ _ ⟨s, behaves sh ok s u⟩
  · rintro h g x y ⟨s, b⟩
    obtain ⟨u, rfl, rfl, rfl⟩ := shown sh ok b
    exact h s u

end Block

/-- An input wire in the samples is what comes in. -/
theorem trace_input {n : Netlist} {lo top : Nat} (sh : shaped n lo top = true) {w i : Nat} (low : i < lo)
    (free : (n.next.all fun r => r.id != i) = true) (s : Env) (u : Nat → Env) (t : Nat) : trace n s u t w i = u t w i :=
  view_input (shaped_sound sh) _ _ low fun r m => by simpa using List.all_eq_true.mp free r m

/-- An output wire in the samples is what the compiled circuit shows. -/
theorem trace_output {n : Netlist} {lo top : Nat} (sh : shaped n lo top = true) {w i : Nat}
    (out : (n.outputs.any fun o => o.width == w && o.id == i) = true) (s : Env) (u : Nat → Env) (t : Nat) :
    trace n s u t w i = n.compiledObserve (n.compiledStateAt s u t) (u t) w i := by
  obtain ⟨o, m, e⟩ := List.any_eq_true.mp out
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact view_observe (shaped_sound sh) _ _ m

end Verilog2Lean.Compose
