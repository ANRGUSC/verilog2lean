import Verilog2Lean.Contract

/-! # Blocks as components, and how they connect

A component is a synchronous machine between two interfaces. In each cycle it computes
its forward outputs from its state and its forward inputs, then its backward outputs, which
may also depend on the wires that come back. The types thus rule out one kind of path inside
a block: from `ready` to `valid`. Every other combinational path is allowed. In a chain
the forward wires settle first, from left to right, and then the backward wires, from right to
left, so every wire has exactly one value although the blocks feed each other (`Comp.run_unique`,
`Comp.run_exists`). A loop needs a block whose outputs come from registers (`Comp.loop`).

`Comp.seq_behaves` says that the runs of two connected components are exactly the pairs
of runs that agree on the wires between them. So a contract proved for one block in any
surroundings applies inside every system, and `Comp.Meets.seq` needs no further argument. -/

namespace Verilog2Lean.Compose

/-- `G` holds the wires that all blocks share, such as the reset. -/
structure Comp (G : Type) (A B : Iface) where
  State : Type
  fwd : State → G → A.fwd → B.fwd
  bwd : State → G → A.fwd → B.bwd → A.bwd
  step : State → G → A.fwd → B.bwd → State

variable {G : Type} {A B C D X : Iface}

namespace Comp

/-- One run. The states and the wires satisfy the equations of the component in every cycle. -/
structure Run (c : Comp G A B) (g : Nat → G) (s : Nat → c.State) (x : Wires A) (y : Wires B) : Prop where
  fwd : ∀ t, y.fwd t = c.fwd (s t) (g t) (x.fwd t)
  bwd : ∀ t, x.bwd t = c.bwd (s t) (g t) (x.fwd t) (y.bwd t)
  next : ∀ t, s (t+1) = c.step (s t) (g t) (x.fwd t) (y.bwd t)

/-- What an observer of the wires can see, from the given first state. -/
def From (c : Comp G A B) (s₀ : c.State) (g : Nat → G) (x : Wires A) (y : Wires B) : Prop :=
  ∃ s, s 0 = s₀ ∧ c.Run g s x y

/-- The same from any first state, as after power-up. -/
def Behaves (c : Comp G A B) (g : Nat → G) (x : Wires A) (y : Wires B) : Prop := ∃ s₀, c.From s₀ g x y

/-- The states, given what comes in. -/
def states (c : Comp G A B) (s₀ : c.State) (g : Nat → G) (a : Nat → A.fwd) (b : Nat → B.bwd) : Nat → c.State
  | 0 => s₀
  | t+1 => c.step (states c s₀ g a b t) (g t) (a t) (b t)

/-- For every first state and all that comes in there is a run. -/
theorem run_exists (c : Comp G A B) (s₀ : c.State) (g : Nat → G) (a : Nat → A.fwd) (b : Nat → B.bwd) :
    ∃ x y, c.From s₀ g x y ∧ x.fwd = a ∧ y.bwd = b :=
  ⟨⟨a, fun t => c.bwd (states c s₀ g a b t) (g t) (a t) (b t)⟩,
   ⟨fun t => c.fwd (states c s₀ g a b t) (g t) (a t), b⟩,
   ⟨states c s₀ g a b, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩, rfl, rfl⟩

/-- There is only one, so the wires have one value in each cycle. -/
theorem run_unique {c : Comp G A B} {s₀ : c.State} {g : Nat → G} {x x' : Wires A} {y y' : Wires B}
    (h : c.From s₀ g x y) (h' : c.From s₀ g x' y') (a : x.fwd = x'.fwd) (b : y.bwd = y'.bwd) : x = x' ∧ y = y' := by
  obtain ⟨s, z, r⟩ := h
  obtain ⟨s', z', r'⟩ := h'
  have e : ∀ t, s t = s' t := by
    intro t
    induction t with
    | zero => rw [z, z']
    | succ t ih => rw [r.next, r'.next, ih, a, b]
  obtain ⟨xf, xb⟩ := x; obtain ⟨xf', xb'⟩ := x'; obtain ⟨yf, yb⟩ := y; obtain ⟨yf', yb'⟩ := y'
  obtain rfl : xf = xf' := a
  obtain rfl : yb = yb' := b
  have hb : xb = xb' := funext fun t => by
    have p := r.bwd t; have q := r'.bwd t; rw [← e] at q; exact p.trans q.symm
  have hf : yf = yf' := funext fun t => by
    have p := r.fwd t; have q := r'.fwd t; rw [← e] at q; exact p.trans q.symm
  rw [hb, hf]; exact ⟨rfl, rfl⟩

/-! ## Connections -/

/-- Two components in a row. The wires between them settle as the text above says. -/
def seq (c : Comp G A B) (d : Comp G B C) : Comp G A C where
  State := c.State × d.State
  fwd s g a := d.fwd s.2 g (c.fwd s.1 g a)
  bwd s g a b := c.bwd s.1 g a (d.bwd s.2 g (c.fwd s.1 g a) b)
  step s g a b := (c.step s.1 g a (d.bwd s.2 g (c.fwd s.1 g a) b), d.step s.2 g (c.fwd s.1 g a) b)

@[inherit_doc] infixr:60 " ⋙ " => seq

/-- Two interfaces side by side. -/
def _root_.Verilog2Lean.Compose.Iface.both (A B : Iface) : Iface := ⟨A.fwd × B.fwd, A.bwd × B.bwd⟩
@[inherit_doc] infixr:65 " ⊗ " => Iface.both

def _root_.Verilog2Lean.Compose.Wires.pair (x : Wires A) (y : Wires B) : Wires (A ⊗ B) :=
  ⟨fun t => (x.fwd t, y.fwd t), fun t => (x.bwd t, y.bwd t)⟩
def _root_.Verilog2Lean.Compose.Wires.fst (x : Wires (A ⊗ B)) : Wires A := ⟨fun t => (x.fwd t).1, fun t => (x.bwd t).1⟩
def _root_.Verilog2Lean.Compose.Wires.snd (x : Wires (A ⊗ B)) : Wires B := ⟨fun t => (x.fwd t).2, fun t => (x.bwd t).2⟩

/-- Two components side by side. -/
def par (c : Comp G A B) (d : Comp G C D) : Comp G (A ⊗ C) (B ⊗ D) where
  State := c.State × d.State
  fwd s g a := (c.fwd s.1 g a.1, d.fwd s.2 g a.2)
  bwd s g a b := (c.bwd s.1 g a.1 b.1, d.bwd s.2 g a.2 b.2)
  step s g a b := (c.step s.1 g a.1 b.1, d.step s.2 g a.2 b.2)

@[inherit_doc] infixr:65 " ∥ " => par

/-- A connection without logic. -/
def wire (G : Type) (A : Iface) : Comp G A A := ⟨Unit, fun _ _ a => a, fun _ _ _ b => b, fun s _ _ _ => s⟩

/-- A component whose outputs come from registers, except that backward outputs may
depend on what arrives in the same cycle. It can close a loop. -/
structure Latched (G : Type) (X : Iface) where
  State : Type
  fwd : State → G → X.fwd
  bwd : State → G → X.fwd → X.bwd
  step : State → G → X.fwd → X.bwd → State

def Latched.comp (r : Latched G X) : Comp G X X := ⟨r.State, fun s g _ => r.fwd s g, fun s g x _ => r.bwd s g x, r.step⟩

/-- Lead the second output of `c` through `r` back to its second input. -/
def loop (c : Comp G (A ⊗ X) (B ⊗ X)) (r : Latched G X) : Comp G A B where
  State := c.State × r.State
  fwd s g a := (c.fwd s.1 g (a, r.fwd s.2 g)).1
  bwd s g a b :=
    (c.bwd s.1 g (a, r.fwd s.2 g) (b, r.bwd s.2 g (c.fwd s.1 g (a, r.fwd s.2 g)).2)).1
  step s g a b :=
    (c.step s.1 g (a, r.fwd s.2 g) (b, r.bwd s.2 g (c.fwd s.1 g (a, r.fwd s.2 g)).2),
     r.step s.2 g (c.fwd s.1 g (a, r.fwd s.2 g)).2
       (c.bwd s.1 g (a, r.fwd s.2 g) (b, r.bwd s.2 g (c.fwd s.1 g (a, r.fwd s.2 g)).2)).2)

/-- Runs of two connected components are pairs of runs with common wires in between. -/
theorem seq_from (c : Comp G A B) (d : Comp G B C) (s₀ : c.State) (t₀ : d.State) (g : Nat → G) (x : Wires A) (z : Wires C) :
    (c ⋙ d).From (s₀, t₀) g x z ↔ ∃ y, c.From s₀ g x y ∧ d.From t₀ g y z := by
  constructor
  · rintro ⟨s, e, r⟩
    refine ⟨⟨fun t => c.fwd (s t).1 (g t) (x.fwd t),
             fun t => d.bwd (s t).2 (g t) (c.fwd (s t).1 (g t) (x.fwd t)) (z.bwd t)⟩,
      ⟨fun t => (s t).1, congrArg Prod.fst e, fun _ => rfl, r.bwd, fun t => congrArg Prod.fst (r.next t)⟩,
      ⟨fun t => (s t).2, congrArg Prod.snd e, r.fwd, fun _ => rfl, fun t => congrArg Prod.snd (r.next t)⟩⟩
  · rintro ⟨y, ⟨s, es, r⟩, ⟨t, et, q⟩⟩
    refine ⟨fun k => (s k, t k), Prod.ext es et, ?_, ?_, ?_⟩
    · intro k; simp only [seq]; rw [← r.fwd, q.fwd]
    · intro k; simp only [seq]; rw [← r.fwd, ← q.bwd, r.bwd]
    · intro k; simp only [seq]; rw [← r.fwd, ← q.bwd, r.next, q.next]

theorem seq_behaves (c : Comp G A B) (d : Comp G B C) (g : Nat → G) (x : Wires A) (z : Wires C) :
    (c ⋙ d).Behaves g x z ↔ ∃ y, c.Behaves g x y ∧ d.Behaves g y z := by
  constructor
  · rintro ⟨⟨s, t⟩, h⟩
    obtain ⟨y, a, b⟩ := (seq_from c d s t g x z).mp h
    exact ⟨y, ⟨s, a⟩, ⟨t, b⟩⟩
  · rintro ⟨y, ⟨s, a⟩, ⟨t, b⟩⟩
    exact ⟨(s, t), (seq_from c d s t g x z).mpr ⟨y, a, b⟩⟩

theorem par_from (c : Comp G A B) (d : Comp G C D) (s₀ : c.State) (t₀ : d.State) (g : Nat → G)
    (x : Wires A) (x' : Wires C) (y : Wires B) (y' : Wires D) :
    (c ∥ d).From (s₀, t₀) g (x.pair x') (y.pair y') ↔ c.From s₀ g x y ∧ d.From t₀ g x' y' := by
  constructor
  · rintro ⟨s, e, r⟩
    exact ⟨⟨fun t => (s t).1, congrArg Prod.fst e, fun t => congrArg Prod.fst (r.fwd t), fun t => congrArg Prod.fst (r.bwd t),
        fun t => congrArg Prod.fst (r.next t)⟩,
      ⟨fun t => (s t).2, congrArg Prod.snd e, fun t => congrArg Prod.snd (r.fwd t), fun t => congrArg Prod.snd (r.bwd t),
        fun t => congrArg Prod.snd (r.next t)⟩⟩
  · rintro ⟨⟨s, es, r⟩, ⟨t, et, q⟩⟩
    exact ⟨fun k => (s k, t k), Prod.ext es et, fun k => Prod.ext (r.fwd k) (q.fwd k), fun k => Prod.ext (r.bwd k) (q.bwd k),
      fun k => Prod.ext (r.next k) (q.next k)⟩

theorem par_behaves (c : Comp G A B) (d : Comp G C D) (g : Nat → G) (x : Wires (A ⊗ C)) (y : Wires (B ⊗ D)) :
    (c ∥ d).Behaves g x y ↔ c.Behaves g x.fst y.fst ∧ d.Behaves g x.snd y.snd := by
  constructor
  · rintro ⟨⟨s, t⟩, h⟩
    obtain ⟨a, b⟩ := (par_from c d s t g x.fst x.snd y.fst y.snd).mp h
    exact ⟨⟨s, a⟩, ⟨t, b⟩⟩
  · rintro ⟨⟨s, a⟩, ⟨t, b⟩⟩
    exact ⟨(s, t), (par_from c d s t g x.fst x.snd y.fst y.snd).mpr ⟨a, b⟩⟩

/-- The same for a loop: its two parts agree on the wires in both directions. -/
theorem loop_behaves (c : Comp G (A ⊗ X) (B ⊗ X)) (r : Latched G X) (g : Nat → G) (x : Wires A) (y : Wires B) :
    (c.loop r).Behaves g x y ↔ ∃ out back, c.Behaves g (x.pair back) (y.pair out) ∧ r.comp.Behaves g out back := by
  constructor
  · rintro ⟨_, s, _, h⟩
    refine ⟨⟨fun t => (c.fwd (s t).1 (g t) (x.fwd t, r.fwd (s t).2 (g t))).2,
        fun t => r.bwd (s t).2 (g t) (c.fwd (s t).1 (g t) (x.fwd t, r.fwd (s t).2 (g t))).2⟩,
      ⟨fun t => r.fwd (s t).2 (g t), fun t => (c.bwd (s t).1 (g t) (x.fwd t, r.fwd (s t).2 (g t))
        (y.bwd t, r.bwd (s t).2 (g t) (c.fwd (s t).1 (g t) (x.fwd t, r.fwd (s t).2 (g t))).2)).2⟩,
      ⟨_, fun t => (s t).1, rfl, fun t => Prod.ext (h.fwd t) rfl, fun t => Prod.ext (h.bwd t) rfl,
        fun t => congrArg Prod.fst (h.next t)⟩,
      ⟨_, fun t => (s t).2, rfl, fun _ => rfl, fun _ => rfl, fun t => congrArg Prod.snd (h.next t)⟩⟩
  · rintro ⟨out, back, ⟨_, s, _, a⟩, ⟨_, q, _, b⟩⟩
    have back_ : ∀ t, r.fwd (q t) (g t) = back.fwd t := fun t => (b.fwd t).symm
    have out_ : ∀ t, (c.fwd (s t) (g t) (x.fwd t, back.fwd t)).2 = out.fwd t := fun t => (congrArg Prod.snd (a.fwd t)).symm
    have ready : ∀ t, r.bwd (q t) (g t) (out.fwd t) = out.bwd t := fun t => (b.bwd t).symm
    refine ⟨_, fun t => (s t, q t), rfl, ?_, ?_, ?_⟩
    · intro t; simp only [loop]; rw [back_]; exact congrArg Prod.fst (a.fwd t)
    · intro t; simp only [loop]; rw [back_, out_, ready]; exact congrArg Prod.fst (a.bwd t)
    · intro t; simp only [loop]; rw [back_, out_, ready]
      refine Prod.ext (a.next t) ?_
      have e : (c.bwd (s t) (g t) (x.fwd t, back.fwd t) (y.bwd t, out.bwd t)).2 = back.bwd t :=
        (congrArg Prod.snd (a.bwd t)).symm
      rw [show r.step (q t) (g t) (out.fwd t) (c.bwd (s t) (g t) (x.fwd t, back.fwd t) (y.bwd t, out.bwd t)).2 =
        r.step (q t) (g t) (out.fwd t) (back.bwd t) by rw [e]]
      exact b.next t

/-! ## Contracts -/

/-- A property of the wires at both interfaces over a whole run. What it assumes of the
surroundings is a part of it, as a premise. -/
def _root_.Verilog2Lean.Compose.Contract (G : Type) (A B : Iface) := (Nat → G) → Wires A → Wires B → Prop

/-- The component meets a contract in all surroundings, from any first state. -/
def Meets (c : Comp G A B) (K : Contract G A B) : Prop := ∀ g x y, c.Behaves g x y → K g x y

/-- Both contracts hold, for some values of the wires in between. -/
def _root_.Verilog2Lean.Compose.Contract.seq (K : Contract G A B) (L : Contract G B C) : Contract G A C :=
  fun g x z => ∃ y, K g x y ∧ L g y z
def _root_.Verilog2Lean.Compose.Contract.par (K : Contract G A B) (L : Contract G C D) : Contract G (A ⊗ C) (B ⊗ D) :=
  fun g x y => K g x.fst y.fst ∧ L g x.snd y.snd

theorem Meets.seq {c : Comp G A B} {d : Comp G B C} {K : Contract G A B} {L : Contract G B C}
    (a : c.Meets K) (b : d.Meets L) : (c ⋙ d).Meets (K.seq L) := by
  intro g x z h
  obtain ⟨y, p, q⟩ := (seq_behaves c d g x z).mp h
  exact ⟨y, a g x y p, b g y z q⟩

theorem Meets.par {c : Comp G A B} {d : Comp G C D} {K : Contract G A B} {L : Contract G C D}
    (a : c.Meets K) (b : d.Meets L) : (c ∥ d).Meets (K.par L) := by
  intro g x y h
  obtain ⟨p, q⟩ := (par_behaves c d g x y).mp h
  exact ⟨a g _ _ p, b g _ _ q⟩

theorem Meets.weaken {c : Comp G A B} {K L : Contract G A B} (a : c.Meets K) (h : ∀ g x y, K g x y → L g x y) :
    c.Meets L := fun g x y b => h g x y (a g x y b)

/-! ## Replacing a block -/

/-- Everything that `c` can show at its wires, `d` can show too. Their states need not have
the same type. -/
def Refines (c d : Comp G A B) : Prop := ∀ g x y, c.Behaves g x y → d.Behaves g x y

/-- A contract carries over from a design to each of its refinements. -/
theorem Refines.meets {c d : Comp G A B} (h : c.Refines d) {K : Contract G A B} (m : d.Meets K) : c.Meets K :=
  fun g x y b => m g x y (h g x y b)

theorem Refines.trans {c d e : Comp G A B} (h : c.Refines d) (k : d.Refines e) : c.Refines e :=
  fun g x y b => k g x y (h g x y b)

/-- A refined block refines the system around it. -/
theorem Refines.seq {c c' : Comp G A B} {d d' : Comp G B C} (h : c.Refines c') (k : d.Refines d') :
    (c ⋙ d).Refines (c' ⋙ d') := by
  intro g x z b
  obtain ⟨y, p, q⟩ := (seq_behaves c d g x z).mp b
  exact (seq_behaves c' d' g x z).mpr ⟨y, h g x y p, k g y z q⟩

theorem Refines.par {c c' : Comp G A B} {d d' : Comp G C D} (h : c.Refines c') (k : d.Refines d') :
    (c ∥ d).Refines (c' ∥ d') := by
  intro g x y b
  obtain ⟨p, q⟩ := (par_behaves c d g x y).mp b
  exact (par_behaves c' d' g x y).mpr ⟨h g _ _ p, k g _ _ q⟩

/-- A relation between states that each cycle preserves, with equal outputs, gives a refinement. -/
theorem refines_of_relation {c d : Comp G A B} (R : c.State → d.State → Prop) (start : ∀ s, ∃ q, R s q)
    (fwd : ∀ s q, R s q → ∀ g a, c.fwd s g a = d.fwd q g a)
    (bwd : ∀ s q, R s q → ∀ g a b, c.bwd s g a b = d.bwd q g a b)
    (step : ∀ s q, R s q → ∀ g a b, R (c.step s g a b) (d.step q g a b)) : c.Refines d := by
  rintro g x y ⟨s₀, s, e, r⟩
  obtain ⟨q₀, h₀⟩ := start s₀
  have rel : ∀ t, R (s t) (states d q₀ g x.fwd y.bwd t) := by
    intro t
    induction t with
    | zero => rw [e]; exact h₀
    | succ t ih => rw [r.next, states]; exact step _ _ ih _ _ _
  exact ⟨q₀, states d q₀ g x.fwd y.bwd, rfl, fun t => by rw [r.fwd, fwd _ _ (rel t)],
    fun t => by rw [r.bwd, bwd _ _ (rel t)], fun _ => rfl⟩

end Comp

/-! ## Assumptions that go round in a circle

Each member of a family of properties may assume the others: all of them in earlier cycles, and
in the same cycle those of lower rank. Combinational paths without a cycle provide such ranks. -/

theorem circular {ι : Type} (rank : ι → Nat) (P : ι → Nat → Prop)
    (h : ∀ i t, (∀ j k, k < t → P j k) → (∀ j, rank j < rank i → P j t) → P i t) : ∀ i t, P i t := by
  have all : ∀ t i, P i t := by
    intro t
    induction t using Nat.strongRecOn with
    | ind t before =>
      have by_rank : ∀ n i, rank i < n → P i t := by
        intro n
        induction n with
        | zero => intro i h; omega
        | succ n ih => exact fun i hi => h i t (fun j k hk => before k hk j) fun j hj => ih j (by omega)
      exact fun i => by_rank (rank i + 1) i (by omega)
  exact fun i t => all t i

/-- Two components in a loop. `c` guarantees `P` if `Q` has held up to and in the same cycle.
`r` answers with `Q` if `P` has held in all earlier cycles. Then both hold always. -/
theorem Comp.loop_circular {c : Comp G (A ⊗ X) (B ⊗ X)} {r : Comp.Latched G X} {P Q : (Nat → G) → Wires X → Nat → Prop}
    {K : Contract G A B}
    (hc : ∀ g x y out back, c.Behaves g (x.pair back) (y.pair out) →
      (∀ t, (∀ k, k ≤ t → Q g back k) → P g out t) ∧ ((∀ t, Q g back t) → K g x y))
    (hr : ∀ g out back, r.comp.Behaves g out back → ∀ t, (∀ k, k < t → P g out k) → Q g back t) :
    (c.loop r).Meets K := by
  intro g x y b
  obtain ⟨out, back, p, q⟩ := (Comp.loop_behaves c r g x y).mp b
  obtain ⟨one, two⟩ := hc g x y out back p
  have both := circular (ι := Bool) (fun i => if i then 1 else 0) (fun i t => if i then P g out t else Q g back t) (by
    intro i t before now
    cases i with
    | true =>
      refine one t fun k hk => ?_
      rcases Nat.lt_or_eq_of_le hk with l | rfl
      · exact before false k l
      · exact now false (by decide)
    | false => exact hr g out back q t fun k hk => before true k hk)
  exact two (both false)

/-! ## Systems of streams

The theorems below hold for all components that meet the contracts, whatever their states and
their logic are. -/

variable {α β γ δ ε : Type}

/-- The contract of a stage, between streams, under a common reset. -/
def stage (cap : Nat) (f : α → β) : Contract Bool (Stream α) (Stream β) := fun rst x y => Stage cap f rst x y
/-- The contract of a merge of two streams. -/
def join (c d : Nat) (f : α → γ) (g : β → γ) : Contract Bool (Stream α ⊗ Stream β) (Stream γ) :=
  fun rst x y => Join c d f g rst x.fst x.snd y

theorem stage_seq {c d : Nat} {f : α → β} {g : β → γ} {S : Comp Bool (Stream α) (Stream β)} {T : Comp Bool (Stream β) (Stream γ)}
    (hS : S.Meets (stage c f)) (hT : T.Meets (stage d g)) : (S ⋙ T).Meets (stage (c+d) (g ∘ f)) :=
  (hS.seq hT).weaken fun _ _ _ ⟨_, a, b⟩ => a.trans b

theorem join_seq {c d e : Nat} {f : α → γ} {g : β → γ} {h : γ → δ} {J : Comp Bool (Stream α ⊗ Stream β) (Stream γ)}
    {S : Comp Bool (Stream γ) (Stream δ)} (hJ : J.Meets (join c d f g)) (hS : S.Meets (stage e h)) :
    (J ⋙ S).Meets (join (c+e) (d+e) (h ∘ f) (h ∘ g)) :=
  (hJ.seq hS).weaken fun _ _ _ ⟨_, a, b⟩ => a.post b

theorem par_join {α' β' : Type} {c d c' d' : Nat} {f' : α' → α} {g' : β' → β} {f : α → γ} {g : β → γ}
    {S : Comp Bool (Stream α') (Stream α)} {T : Comp Bool (Stream β') (Stream β)} {J : Comp Bool (Stream α ⊗ Stream β) (Stream γ)}
    (hS : S.Meets (stage c' f')) (hT : T.Meets (stage d' g')) (hJ : J.Meets (join c d f g)) :
    ((S ∥ T) ⋙ J).Meets (join (c'+c) (d'+d) (f ∘ f') (g ∘ g')) :=
  ((hS.par hT).seq hJ).weaken fun _ _ _ ⟨_, ⟨a, b⟩, j⟩ => Join.pre a b j

theorem wire_meets : (Comp.wire Bool (Stream α)).Meets (stage 0 id) := by
  rintro g ⟨f, b⟩ ⟨f', b'⟩ ⟨_, s, _, r⟩
  obtain rfl : f' = f := funext r.fwd
  obtain rfl : b = b' := funext r.bwd
  exact Stage.refl g _

theorem wire_from {G : Type} {A : Iface} (g : Nat → G) (x : Wires A) : (Comp.wire G A).From () g x x :=
  ⟨fun _ => (), rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

/-- A buffer, a transform and a second buffer in a row: whatever leaves is `f` of what entered, in
order, with none lost or repeated, and everything leaves if the receiver is willing. -/
theorem pipeline {m n k : Nat} {f : α → β}
    {buffer : Comp Bool (Stream α) (Stream α)} {transform : Comp Bool (Stream α) (Stream β)} {slot : Comp Bool (Stream β) (Stream β)}
    (hb : buffer.Meets (stage m id)) (ht : transform.Meets (stage n f)) (hs : slot.Meets (stage k id)) :
    (buffer ⋙ transform ⋙ slot).Meets (stage (m + (n + k)) f) :=
  stage_seq hb (stage_seq ht hs)

/-- Two buffers feed a merge, whose output passes a transform and another buffer. -/
theorem funnel {m₁ m₂ c d n k : Nat} {f : α → β}
    {one two : Comp Bool (Stream α) (Stream α)} {merge : Comp Bool (Stream α ⊗ Stream α) (Stream α)}
    {transform : Comp Bool (Stream α) (Stream β)} {slot : Comp Bool (Stream β) (Stream β)}
    (h₁ : one.Meets (stage m₁ id)) (h₂ : two.Meets (stage m₂ id)) (hm : merge.Meets (join c d id id))
    (ht : transform.Meets (stage n f)) (hs : slot.Meets (stage k id)) :
    (((one ∥ two) ⋙ merge) ⋙ transform ⋙ slot).Meets (join (m₁ + c + (n + k)) (m₂ + d + (n + k)) f f) :=
  join_seq (par_join h₁ h₂ hm) (stage_seq ht hs)

end Verilog2Lean.Compose
