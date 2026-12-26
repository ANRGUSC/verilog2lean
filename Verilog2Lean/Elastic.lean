import Verilog2Lean.Block
import Verilog2Lean.Temporal

/-! # Contracts from rules about single cycles

A block meets `Stage` or `Join` if one can read from its wires which words are inside, such that
a few rules hold for each pair of successive samples. The rules are circuit expressions, so a SAT
solver can prove them and Lean's kernel can replay the proof (Induct.lean). This file derives
the contracts, which speak about all cycles, from the rules.

The rules use two numbers read from the state, `rank` and `wait`. Each has to fall in every
cycle in which the block makes a sender wait, or has a word inside and shows none. -/

namespace Verilog2Lean.Compose
open Circuit Induct Queue

variable {α β γ : Type}

/-! ## Histories -/

/-- `H` lists the words that have entered, `W` those inside, and `y` is where they leave. -/
structure Flow (cap : Nat) (rst : Nat → Bool) (H W : Nat → List β) (y : Chan β) (wait : Nat → Nat) : Prop where
  keep : ∀ t, Since rst t → rst t = false → ∃ E, H (t+1) = H t ++ E ∧ W t ++ E = y.pass t ++ W (t+1)
  clear : ∀ t, rst t = true → H (t+1) = [] ∧ W (t+1) = []
  room : ∀ t, Since rst t → (W t).length ≤ cap
  wake : ∀ t, Since rst t → rst t = false → W t ≠ [] → y.valid t = false → wait (t+1) < wait t

namespace Flow
variable {cap : Nat} {rst : Nat → Bool} {H W : Nat → List β} {y : Chan β} {wait : Nat → Nat}

theorem balance (h : Flow cap rst H W y wait) (t : Nat) (s : Since rst t) : log rst y t ++ W t = H t := by
  induction t with
  | zero => obtain ⟨r, l, _⟩ := s; omega
  | succ t ih =>
    cases e : rst t with
    | true => rw [log_reset y e, (h.clear t e).1, (h.clear t e).2]; rfl
    | false =>
      have s' : Since rst t := (since_succ.mp s).resolve_right (by rw [e]; decide)
      obtain ⟨E, a, b⟩ := h.keep t s' e
      rw [log_step y e, a, List.append_assoc, ← b, ← List.append_assoc, ih s']

theorem order (h : Flow cap rst H W y wait) (t : Nat) (s : Since rst t) : log rst y t <+: H t :=
  ⟨W t, h.balance t s⟩

theorem size (h : Flow cap rst H W y wait) (t : Nat) (s : Since rst t) : (H t).length ≤ (log rst y t).length + cap := by
  have := h.room t s
  rw [← h.balance t s, List.length_append]; omega

theorem mono (h : Flow cap rst H W y wait) {r m n : Nat} (s : Settled rst r) (l : r < m) (le : m ≤ n) : H m <+: H n := by
  induction le with
  | refl => exact List.prefix_refl _
  | @step n le ih =>
    simp only [Nat.le_eq] at le
    obtain ⟨E, a, _⟩ := h.keep n (s.since (by omega)) (s.2 n (by omega))
    exact ih.trans (a ▸ List.prefix_append ..)

/-- A word inside comes out some day. -/
theorem next (h : Flow cap rst H W y wait) {r : Nat} (s : Settled rst r) (held : ∀ t, r < t → Held rst y t) (w : Willing y)
    {t : Nat} (l : r < t) (some_ : W t ≠ []) : ∃ k, t ≤ k ∧ y.fire k = true := by
  generalize e : wait t = n
  induction n using Nat.strongRecOn generalizing t with
  | ind n ih =>
    cases v : y.valid t with
    | true =>
      obtain ⟨k, a, b, _⟩ := taken s l held w v
      exact ⟨k, a, b⟩
    | false =>
      have calm := s.2 t l
      have less := h.wake t (s.since l) calm some_ v
      obtain ⟨E, _, b⟩ := h.keep t (s.since l) calm
      have still : W (t+1) ≠ [] := by
        rw [Wires.pass, Wires.fire, v] at b
        simp only [Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append] at b
        rw [← b]; intro z; exact some_ (List.append_eq_nil_iff.mp z).1
      obtain ⟨k, a, b⟩ := ih _ (e ▸ less) (by omega) still rfl
      exact ⟨k, by omega, b⟩

theorem delivers (h : Flow cap rst H W y wait) {r : Nat} (s : Settled rst r) (held : ∀ t, r < t → Held rst y t) (w : Willing y)
    {n : Nat} (l : r < n) : ∃ k, n ≤ k ∧ (H n).length ≤ (log rst y k).length := by
  have go : ∀ m, m ≤ (H n).length → ∃ k, n ≤ k ∧ m ≤ (log rst y k).length := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨n, Nat.le_refl _, Nat.zero_le _⟩
    | succ m ih =>
      intro hm
      obtain ⟨k, hk, a⟩ := ih (by omega)
      by_cases done : m + 1 ≤ (log rst y k).length
      · exact ⟨k, hk, done⟩
      have some_ : W k ≠ [] := by
        intro z
        have b := h.balance k (s.since (by omega))
        rw [z, List.append_nil] at b
        have := (h.mono s l hk).length_le
        rw [← b] at this; omega
      obtain ⟨j, hj, f⟩ := h.next s held w (show r < k by omega) some_
      refine ⟨j+1, by omega, ?_⟩
      have := (s.mono y (show r < k by omega) hj).length_le
      rw [log_step y (s.2 j (by omega)), Wires.pass, ite_eq_left f, List.length_append, List.length_singleton]
      omega
  exact go _ (Nat.le_refl _)

end Flow

/-- A sender does not wait forever if a number falls whenever it waits while the receiver is willing. -/
theorem willing_of_rank {x : Chan α} {z : Chan β} (r : Nat) (w : Willing z) (rank : Nat → Nat)
    (h : ∀ t, r < t → x.valid t = true → x.ready t = false →
      rank (t+1) ≤ rank t ∧ ((z.valid t = true → z.ready t = true) → rank (t+1) < rank t)) : Willing x := by
  intro t
  obtain ⟨k, hk, g⟩ := Temporal.eventuallyOfRank (fun _ => True) (fun k => x.valid k = true → x.ready k = true)
    (fun k => z.valid k = true → z.ready k = true) rank (t+r+1) trivial w (by
      intro k hk _
      cases v : x.valid k with
      | false => exact .inl fun e => by cases e
      | true =>
        cases e : x.ready k with
        | true => exact .inl fun _ => rfl
        | false => exact .inr ⟨trivial, h k (by omega) v e⟩)
  exact ⟨k, by omega, g⟩

/-! ## Rules as circuit expressions -/

/-- Pins of a stream. -/
structure Ports where
  valid : Nat
  data : Nat
  ready : Nat
  apart : valid ≠ data := by decide

def Ports.plug (p : Ports) (w : Nat) : Plug (Stream (BitVec w)) := .stream w p.valid p.data p.ready p.apart
def Ports.fire (p : Ports) : Expr 1 := .bin .and (.input p.valid) (.input p.ready)
/-- A word is on offer and not taken. -/
def Ports.waits (p : Ports) : Expr 1 := .bin .and (.input p.valid) (.inv (.input p.ready))
/-- The offer of the first sample of a window is kept in the second. -/
def Ports.holds (p : Ports) (w : Nat) : Expr 1 :=
  implies (place 0 p.waits)
    (.bin .and (place 1 (.input p.valid)) (.cmp .eq (place 1 (.input p.data : Expr w)) (place 0 (.input p.data))))

/-- The reset is not active. -/
def calm (reset : Nat) (high : Bool) : Expr 1 := if high then .inv (.input reset) else .input reset
def calms (reset : Nat) (high : Bool) : Expr 1 := .bin .and (place 0 (calm reset high)) (place 1 (calm reset high))

/-- If the sender waits, the rank does not grow, and falls unless the receiver refuses a word. -/
def patience (r : Nat) (rank : Expr r) (x y : Ports) : Expr 1 :=
  implies (place 0 x.waits)
    (.bin .and (.cmp .ule (place 1 rank) (place 0 rank))
      (implies (place 0 (implies (.input y.valid) (.input y.ready))) (.cmp .ult (place 1 rank) (place 0 rank))))

/-- How to read the words inside a block, in the way of Queue.lean, and its two ranks. -/
structure Inside (v c a k : Nat) where
  count : Expr c
  cells : List (Expr v)
  ring : Bool
  front : Expr a
  wait : Expr k

variable {w w₁ w₂ v c a k r r₁ r₂ : Nat}

def Inside.queue (i : Inside v c a k) (reset : Nat) (high : Bool) (y : Ports) (put : Expr 1) (data : Expr v) : Queue v c a where
  live := calm reset high
  count := i.count
  cells := i.cells
  ring := i.ring
  front := i.front
  put := put
  take := y.fire
  data := data
  out := .input y.data
  delay := 0

/-- A block with words inside and none on offer comes closer to offering one. -/
def Inside.wakes (i : Inside v c a k) (reset : Nat) (high : Bool) (y : Ports) : Expr 1 :=
  implies (place 0 (calm reset high)) (implies (.inv (.cmp .eq (place 0 i.count) (.lit 0)))
    (implies (.inv (place 0 (.input y.valid))) (.cmp .ult (place 1 i.wait) (place 0 i.wait))))

/-- The function that an expression over a single wire computes. The number of the wire does not matter. -/
def _root_.Verilog2Lean.Circuit.Expr.fn (e : Expr v) (w : Nat) (x : BitVec w) : BitVec v := e.eval fun n _ => x.setWidth n
/-- The same applied to a pin. -/
def _root_.Verilog2Lean.Circuit.Expr.onto (e : Expr v) (i : Nat) : Expr v := e.plug fun _ _ => .input i
def _root_.Verilog2Lean.Circuit.Expr.over (e : Expr v) (w : Nat) : Bool := (Sweep.reads e).all fun p => p.1 == w

theorem onto_eval {e : Expr v} {w : Nat} (ok : e.over w = true) (i : Nat) (env : Env) :
    (e.onto i).eval env = e.fn w (env w i) := by
  rw [Expr.onto, eval_plug, Expr.fn]
  refine Sweep.eval_reads e fun p hp => ?_
  have := List.all_eq_true.mp ok p hp
  obtain ⟨m, j⟩ := p
  obtain rfl : m = w := by simpa using this
  simp [connect, Expr.eval]

theorem inv_one {x : BitVec 1} : ~~~x = 1 ↔ x ≠ 1 := by
  have : ∀ x : BitVec 1, ~~~x = 1 ↔ x ≠ 1 := by decide
  exact this x

theorem calm_eval (reset : Nat) (high : Bool) (e : Env) :
    (calm reset high).eval e = 1 ↔ ((e 1 reset == 1) == high) = false := by
  have : ∀ (x : BitVec 1), (~~~x = 1 ↔ ((x == 1) == true) = false) ∧ (x = 1 ↔ ((x == 1) == false) = false) := by decide
  cases high
  · exact (this _).2
  · exact (this _).1

section Reading
variable {n : Netlist} {s : Env} {u : Nat → Env} {reset : Nat} {high : Bool}

/-- Whether the reset is active in each sample. -/
def resets (reset : Nat) (high : Bool) (v : Nat → Env) (t : Nat) : Bool := (v t 1 reset == 1) == high

/-- What the solver and the kernel have to establish: the rules in every cycle after a reset in the
first sample, and that a reset leaves no word inside. -/
structure Ruled (n : Netlist) (reset : Nat) (high : Bool) (count : Expr c) (rules : List Fact) : Prop where
  after : ∀ s u, resets reset high (trace n s u) 0 = true → ∀ t, 1 ≤ t → ∀ f ∈ rules, f.Holds 2 (from_ n s u t)
  clear : ∀ s u t, resets reset high (trace n s u) t = true → count.eval (trace n s u (t+1)) = 0

/-- A run looked at from a later cycle on is a run. -/
theorem trace_shift (n : Netlist) (s : Env) (u : Nat → Env) (r t : Nat) :
    trace n s u (r+t) = trace n (n.compiledStateAt s u r) (fun i => u (r+i)) t := by
  have st : ∀ t, n.compiledStateAt s u (r+t) = n.compiledStateAt (n.compiledStateAt s u r) (fun i => u (r+i)) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [← Nat.add_assoc, Netlist.compiledStateAt, ih]; rfl
  rw [trace, trace, st]

/-- The rules hold in every cycle with a reset somewhere before it. -/
theorem Ruled.since {count : Expr c} {rules : List Fact} (h : Ruled n reset high count rules) {t : Nat}
    (l : Since (resets reset high (trace n s u)) t) : ∀ f ∈ rules, f.Holds 2 (from_ n s u t) := by
  obtain ⟨r, lt, e⟩ := l
  have a := h.after (n.compiledStateAt s u r) (fun i => u (r+i)) (by
    rw [resets, ← trace_shift n s u r 0]; exact e) (t-r) (by omega)
  have same : from_ n (n.compiledStateAt s u r) (fun i => u (r+i)) (t-r) = from_ n s u t := by
    funext f
    rw [from_, from_, ← trace_shift, show r + (t-r+f) = t+f by omega]
  rwa [same] at a

theorem window_place {e : Expr 1} {t : Nat} (h : (Fact.over e).Holds 2 (from_ n s u t)) : e.eval (window 2 (from_ n s u t)) = 1 := h

theorem from_at (t f : Nat) : from_ n s u t f = trace n s u (t+f) := rfl

/-- The wires of a stream, as they are in the samples. -/
abbrev chan (n : Netlist) (s : Env) (u : Nat → Env) (p : Ports) (w : Nat) : Chan (BitVec w) := (p.plug w).wires (trace n s u)

theorem chan_valid (p : Ports) (t : Nat) : (chan n s u p w).valid t = true ↔ trace n s u t 1 p.valid = 1 := by
  change (trace n s u t 1 p.valid == 1) = true ↔ _; exact beq_iff_eq
theorem chan_ready (p : Ports) (t : Nat) : (chan n s u p w).ready t = true ↔ trace n s u t 1 p.ready = 1 := by
  change (trace n s u t 1 p.ready == 1) = true ↔ _; exact beq_iff_eq
theorem chan_data (p : Ports) (t : Nat) : (chan n s u p w).data t = trace n s u t w p.data := rfl
theorem chan_fire (p : Ports) (t : Nat) : (chan n s u p w).fire t = true ↔ p.fire.eval (trace n s u t) = 1 := by
  rw [Wires.fire, Bool.and_eq_true, chan_valid, chan_ready]; exact and_one.symm

theorem chan_waits (p : Ports) (t : Nat) :
    (place 0 p.waits).eval (window 2 (from_ n s u t)) = 1 ↔
      (chan n s u p w).valid t = true ∧ (chan n s u p w).ready t = false := by
  rw [place_eval (by decide), ← Bool.not_eq_true, chan_valid, chan_ready]
  exact and_one.trans (and_congr Iff.rfl inv_one)

/-- With no reset in either sample, the rule `holds` says that the offer is held. -/
theorem holds_eval (p : Ports) (t : Nat) :
    (p.holds w).eval (window 2 (from_ n s u t)) = 1 ↔ ((chan n s u p w).valid t = true → (chan n s u p w).ready t = false →
      (chan n s u p w).valid (t+1) = true ∧ (chan n s u p w).data (t+1) = (chan n s u p w).data t) := by
  rw [Ports.holds, implies_eval, chan_waits (w := w), and_imp]
  refine imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
  refine and_one.trans (and_congr ?_ ?_)
  · rw [place_eval (by decide), chan_valid]; rfl
  · refine eq_eval.trans ?_
    rw [place_eval (by decide), place_eval (by decide)]; rfl

theorem calms_eval (t : Nat) : (calms reset high).eval (window 2 (from_ n s u t)) = 1 ↔
    resets reset high (trace n s u) t = false ∧ resets reset high (trace n s u) (t+1) = false := by
  refine and_one.trans ?_
  rw [place_eval (by decide), place_eval (by decide), calm_eval, calm_eval]; rfl

/-- The rule `patience` in terms of the wires. -/
theorem patience_eval {rank : Expr r} {x y : Ports} {w v : Nat} {t : Nat}
    (h : (patience r rank x y).eval (window 2 (from_ n s u t)) = 1) :
    (chan n s u x w).valid t = true → (chan n s u x w).ready t = false →
      (rank.eval (trace n s u (t+1))).toNat ≤ (rank.eval (trace n s u t)).toNat ∧
      (((chan n s u y v).valid t = true → (chan n s u y v).ready t = true) →
        (rank.eval (trace n s u (t+1))).toNat < (rank.eval (trace n s u t)).toNat) := by
  intro a b
  have := and_one.mp (implies_eval.mp h ((chan_waits x t).mpr ⟨a, b⟩))
  refine ⟨?_, fun g => ?_⟩
  · have := ule_eval.mp this.1
    rwa [place_eval (by decide), place_eval (by decide)] at this
  · have := ult_eval.mp (implies_eval.mp this.2 (by
      rw [place_eval (by decide), implies_eval]
      intro q; exact (chan_ready (w := v) y t).mp (g ((chan_valid y t).mpr q))))
    rwa [place_eval (by decide), place_eval (by decide)] at this

/-- A checked queue gives a flow. -/
theorem Inside.flow (i : Inside v c a k) (y : Ports) (put : Expr 1) (data : Expr v) {rules : List Fact}
    (size : 2 * i.cells.length < 2^(c+a+2)) (h : Ruled n reset high i.count rules)
    (laws : ∀ f ∈ (i.queue reset high y put data).laws, f ∈ rules) (wakes : Fact.over (i.wakes reset high y) ∈ rules)
    (H : Nat → List (BitVec v)) (start : ∀ t, resets reset high (trace n s u) t = true → H (t+1) = [])
    (grow : ∀ t, Since (resets reset high (trace n s u)) t → resets reset high (trace n s u) t = false →
      H (t+1) = H t ++ if put.eval (trace n s u t) = 1 then [data.eval (trace n s u t)] else []) :
    Flow i.cells.length (resets reset high (trace n s u)) H (fun t => (i.queue reset high y put data).words (trace n s u t))
      (chan n s u y v) (fun t => (i.wait.eval (trace n s u t)).toNat) := by
  let q := i.queue reset high y put data
  have step : ∀ t, Since (resets reset high (trace n s u)) t → q.Step (from_ n s u t) 0 := by
    intro t l
    refine q.step (by change 0 < 2; decide) size (fun f m => h.since l f (laws f m)) ?_
    have := h.since l.succ _ (laws _ (List.head_mem (l := q.laws) (by simp [Queue.laws])))
    have e : (fun f => from_ n s u t (1+f)) = from_ n s u (t+1) := by
      funext f; simp only [from_]; congr 1; omega
    rwa [e]
  constructor
  · intro t l e
    refine ⟨_, grow t l e, ?_⟩
    have live : q.live.eval (trace n s u t) = 1 := (calm_eval reset high _).mpr e
    have st := step t l
    have w := st.words live
    change q.words (trace n s u (t+1)) = (q.offered (trace n s u t)).drop (y.fire.eval (trace n s u t)).toNat at w
    rw [w, Wires.pass]
    change q.offered (trace n s u t) = _
    rcases bit (y.fire.eval (trace n s u t)) with z | o
    · rw [ite_eq_right (by rw [chan_fire, z]; decide), z]; rfl
    · rw [ite_eq_left ((chan_fire y t).mpr o), o]
      exact st.front live o
  · intro t e
    refine ⟨start t e, ?_⟩
    change (List.range (i.count.eval (trace n s u (t+1))).toNat).map _ = []
    rw [h.clear s u t e]; simp
  · intro t l
    have top := h.since l _ (laws _ (List.head_mem (l := q.laws) (by simp [Queue.laws])))
    have top := ule_eval.mp (show (Expr.cmp .ule _ _).eval (trace n s u t) = 1 from top)
    simp only [wide, lit, Expr.eval] at top
    rw [toNat_wide (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by change i.cells.length < _; omega)] at top
    change ((List.range (i.count.eval (trace n s u t)).toNat).map _).length ≤ _
    rw [List.length_map, List.length_range]; exact top
  · intro t l e some_ idle
    have rule := implies_eval.mp (h.since l _ wakes) (by rw [place_eval (by decide)]; exact (calm_eval reset high _).mpr e)
    have rule := implies_eval.mp rule (inv_one.mpr (by
      intro z
      have z := eq_eval.mp z
      rw [place_eval (by decide)] at z
      apply some_
      change (List.range (i.count.eval (trace n s u t)).toNat).map _ = []
      rw [show i.count.eval (trace n s u t) = 0 from z]; simp))
    have rule := ult_eval.mp (implies_eval.mp rule (inv_one.mpr (by
      rw [place_eval (by decide)]
      intro z
      have := (chan_valid (w := v) y t).mpr z
      rw [idle] at this; cases this)))
    rwa [place_eval (by decide), place_eval (by decide)] at rule

end Reading

/-- The reset is active. -/
def active (reset : Nat) (high : Bool) : Expr 1 := if high then .input reset else .inv (.input reset)

theorem active_eval (reset : Nat) (high : Bool) (e : Env) : (active reset high).eval e = 1 ↔ ((e 1 reset == 1) == high) = true := by
  have : ∀ (x : BitVec 1), (x = 1 ↔ ((x == 1) == true) = true) ∧ (~~~x = 1 ↔ ((x == 1) == false) = true) := by decide
  cases high
  · exact (this _).2
  · exact (this _).1

/-- The rules follow from a checked claim that starts with a reset, and from a check of one reset cycle. -/
theorem ruled_of {n : Netlist} {lo top reset : Nat} {high : Bool} {count : Expr c} {rules : List Fact} {k : Claim} {p : Proof}
    (sh : shaped n lo top = true) (always : k.always = []) (start : k.start = [] ∨ k.start = [active reset high]) (held : k.hold ≤ 1) (first : k.first ≤ 1)
    (laws : ∀ s u, k.Assumed n s u → ∀ t, k.first ≤ t → ∀ f ∈ rules, f.Holds 2 (from_ n s u t))
    (clear : check n p ([active reset high].map (.at 0)) ([Expr.cmp .eq count (.lit 0)].map (.at 1)) = true) :
    Ruled n reset high count rules where
  after s u h t late := by
    refine laws s u ⟨?_, ?_⟩ t (by omega)
    · intro x hx e he
      have hx : x = 0 := by omega
      subst hx
      rcases start with z | z
      · rw [z] at he; cases he
      · rw [z] at he
        cases List.mem_singleton.mp he
        exact (active_eval reset high _).mpr h
    · intro _ e he; rw [always] at he; cases he
  clear s u t h := eq_eval.mp (after sh clear s u t (by
    intro e he
    cases List.mem_singleton.mp he
    exact (active_eval reset high _).mpr h) _ (List.mem_singleton.mpr rfl))

/-- The expression that is the wire itself computes the identity. -/
theorem fn_id {w i : Nat} : (Expr.input i : Expr w).fn w = id := by funext x; simp [Expr.fn, Expr.eval]

/-! ## Blocks with one stream in and one out -/

/-- What to prove about a block with input `x` and output `y` that applies `fn` to each word. -/
def stageRules (i : Inside v c a k) (w : Nat) (fn : Expr v) (r : Nat) (rank : Expr r) (reset : Nat) (high : Bool) (x y : Ports) : List Fact :=
  .over (implies (calms reset high) (implies (x.holds w) (y.holds v))) ::
  .over (implies (calms reset high) (implies (x.holds w) (patience r rank x y))) ::
  .over (i.wakes reset high y) ::
  (i.queue reset high y x.fire (fn.onto x.data)).laws

def stageBlock (n : Netlist) (w v reset : Nat) (high : Bool) (x y : Ports) : Block (Stream (BitVec w)) (Stream (BitVec v)) :=
  ⟨n, reset, high, x.plug w, y.plug v⟩

theorem held_of {n : Netlist} {s : Env} {u : Nat → Env} {reset : Nat} {high : Bool} {x : Ports} {t : Nat}
    (h : Held (resets reset high (trace n s u)) (chan n s u x w) t)
    (c : (calms reset high).eval (window 2 (from_ n s u t)) = 1) : (x.holds w).eval (window 2 (from_ n s u t)) = 1 :=
  (holds_eval x t).mpr (h ((calms_eval t).mp c).1 ((calms_eval t).mp c).2)

theorem calms_later {n : Netlist} {s : Env} {u : Nat → Env} {reset : Nat} {high : Bool} {r t : Nat}
    (h : Settled (resets reset high (trace n s u)) r) (l : r < t) : (calms reset high).eval (window 2 (from_ n s u t)) = 1 :=
  (calms_eval t).mpr ⟨h.2 t l, h.2 (t+1) (by omega)⟩

/-- Rules about pairs of samples give the contract for every infinite run. -/
theorem stage_meets {n : Netlist} {lo top reset : Nat} {high : Bool} {x y : Ports} (i : Inside v c a k) (fn : Expr v) (rank : Expr r)
    (sh : shaped n lo top = true) (ok : (stageBlock n w v reset high x y).proper lo = true) (one : fn.over w = true)
    (size : 2 * i.cells.length < 2^(c+a+2)) (h : Ruled n reset high i.count (stageRules i w fn r rank reset high x y)) :
    (stageBlock n w v reset high x y).comp.Meets (stage i.cells.length (fn.fn w)) := by
  refine (Block.meets_iff sh ok).mpr fun s u => ?_
  change Stage _ _ (resets reset high (trace n s u)) (chan n s u x w) (chan n s u y v)
  have flow := i.flow (s := s) (u := u) y x.fire (fn.onto x.data) size h
    (fun f m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    (fun t => (log (resets reset high (trace n s u)) (chan n s u x w) t).map (fn.fn w))
    (fun t e => by simp only [log_reset _ e, List.map_nil]) (fun t _ e => by
      simp only [log_step _ e, List.map_append, Wires.pass]
      by_cases f : (chan n s u x w).fire t = true
      · rw [ite_eq_left f, ite_eq_left ((chan_fire x t).mp f), onto_eval one]; rfl
      · rw [ite_eq_right f, ite_eq_right fun q => f ((chan_fire x t).mpr q)]; rfl)
  have held : ∀ t, Since (resets reset high (trace n s u)) t → Held (resets reset high (trace n s u)) (chan n s u x w) t →
      Held (resets reset high (trace n s u)) (chan n s u y v) t := by
    intro t l hx a b
    have cs := (calms_eval (n := n) (s := s) (u := u) t).mpr ⟨a, b⟩
    exact (holds_eval y t).mp (implies_eval.mp (implies_eval.mp (h.since l _ List.mem_cons_self) cs) (held_of hx cs))
  constructor
  · exact flow.order
  · intro t l
    have := flow.size t l
    simpa using this
  · exact held
  · intro r₀ s₀ hx hy
    refine willing_of_rank r₀ hy (fun t => (rank.eval (trace n s u t)).toNat) fun t l v₀ e => ?_
    have cs := calms_later s₀ l
    exact patience_eval (implies_eval.mp (implies_eval.mp (h.since (s₀.since l) _ (List.mem_cons_of_mem _ List.mem_cons_self)) cs)
      (held_of (hx t l) cs)) v₀ e
  · intro r₀ s₀ hx hy m l
    have := flow.delivers s₀ (fun t l => held t (s₀.since l) (hx t l)) hy l
    simpa using this

/-! ## Blocks that merge two streams -/

/-- What to prove about a block with inputs `x` and `y` and output `z`. -/
def joinRules (i : Inside v c a k) (w₁ w₂ : Nat) (f g : Expr v) (r₁ r₂ : Nat) (rank₁ : Expr r₁) (rank₂ : Expr r₂)
    (reset : Nat) (high : Bool) (x y z : Ports) : List Fact :=
  .over (implies (calms reset high) (implies (x.holds w₁) (implies (y.holds w₂) (z.holds v)))) ::
  .over (implies (calms reset high) (implies (x.holds w₁) (implies (y.holds w₂) (patience r₁ rank₁ x z)))) ::
  .over (implies (calms reset high) (implies (x.holds w₁) (implies (y.holds w₂) (patience r₂ rank₂ y z)))) ::
  .over (i.wakes reset high z) ::
  .at 0 (implies (calm reset high) (.inv (.bin .and x.fire y.fire))) ::
  (i.queue reset high z (.bin .or x.fire y.fire) (.mux y.fire (g.onto y.data) (f.onto x.data))).laws

def joinBlock (n : Netlist) (w₁ w₂ v reset : Nat) (high : Bool) (x y z : Ports)
    (h : ∀ p ∈ (x.plug w₁).fwd.pins, ∀ q ∈ (y.plug w₂).fwd.pins, p.2 ≠ q.2 := by decide)
    (k : ∀ p ∈ (x.plug w₁).bwd.pins, ∀ q ∈ (y.plug w₂).bwd.pins, p.2 ≠ q.2 := by decide) :
    Block (Stream (BitVec w₁) ⊗ Stream (BitVec w₂)) (Stream (BitVec v)) :=
  ⟨n, reset, high, .both (x.plug w₁) (y.plug w₂) h k, z.plug v⟩

/-- All words that have entered, each with its source. -/
def arrivals (rst : Nat → Bool) (x : Chan α) (y : Chan β) (f : α → γ) (g : β → γ) : Nat → List (Bool × γ)
  | 0 => []
  | t+1 => if rst t then [] else arrivals rst x y f g t ++ ((x.pass t).map (fun a => (false, f a)) ++ (y.pass t).map (fun b => (true, g b)))

theorem side_same (b : Bool) (f : α → γ) (l : List α) : side b (l.map fun a => (b, f a)) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [side, List.map_cons, List.filter_cons] at ih ⊢; simp [ih]

theorem side_other {b d : Bool} (h : d ≠ b) (f : α → γ) (l : List α) : side b (l.map fun a => (d, f a)) = [] := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [side, List.map_cons, List.filter_cons] at ih ⊢; simp [h] at ih ⊢

theorem arrivals_first (rst : Nat → Bool) (x : Chan α) (y : Chan β) (f : α → γ) (g : β → γ) (t : Nat) :
    side false (arrivals rst x y f g t) = (log rst x t).map f := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [arrivals, log]
    split
    · rfl
    · rw [side_append, side_append, ih, side_same, side_other (by decide), List.append_nil, List.map_append]

theorem arrivals_second (rst : Nat → Bool) (x : Chan α) (y : Chan β) (f : α → γ) (g : β → γ) (t : Nat) :
    side true (arrivals rst x y f g t) = (log rst y t).map g := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [arrivals, log]
    split
    · rfl
    · rw [side_append, side_append, ih, side_same, side_other (by decide), List.nil_append, List.map_append]

theorem Flow.trail {cap : Nat} {rst : Nat → Bool} {x : Chan α} {y : Chan β} {z : Chan γ} {f : α → γ} {g : β → γ}
    {W : Nat → List γ} {wait : Nat → Nat} (h : Flow cap rst (fun t => (arrivals rst x y f g t).map Prod.snd) W z wait)
    (held : ∀ t, Since rst t → Held rst x t → Held rst y t → Held rst z t) :
    Trail cap cap f g rst x y z fun t => (arrivals rst x y f g t).take (log rst z t).length := by
  have size : ∀ t, Since rst t → (arrivals rst x y f g t).length ≤ (log rst z t).length + cap := fun t s => by
    have := h.size t s; simpa using this
  have grow : ∀ t, rst t = false → arrivals rst x y f g t <+: arrivals rst x y f g (t+1) := fun t e => by
    rw [arrivals, ite_eq_right (by rw [e]; decide)]; exact List.prefix_append ..
  constructor
  · intro t s
    rw [List.map_take]
    exact (List.prefix_iff_eq_take.mp (h.order t s)).symm
  · intro t _; rw [← arrivals_first rst x y f g]; exact side_prefix (List.take_prefix ..)
  · intro t _; rw [← arrivals_second rst x y f g]; exact side_prefix (List.take_prefix ..)
  · intro t s
    have a := side_drop false (arrivals rst x y f g t) (log rst z t).length
    have := size t s
    have b := congrArg List.length (arrivals_first rst x y f g t)
    rw [List.length_map] at b; omega
  · intro t s
    have a := side_drop true (arrivals rst x y f g t) (log rst z t).length
    have := size t s
    have b := congrArg List.length (arrivals_second rst x y f g t)
    rw [List.length_map] at b; omega
  · intro t s e
    refine List.prefix_of_prefix_length_le ((List.take_prefix ..).trans (grow t e)) (List.take_prefix ..) ?_
    have a := (log_mono (rst := rst) z (show t ≤ t+1 by omega) fun k p q => by rw [show k = t by omega]; exact e).length_le
    have b := (grow t e).length_le
    simp only [List.length_take]; omega
  · intro r s hx hy hz n l
    obtain ⟨k, hk, d⟩ := h.delivers s (fun t l => held t (s.since l) (hx t l) (hy t l)) hz l
    have d : (arrivals rst x y f g n).length ≤ (log rst z k).length := by simpa using d
    have long : ∀ k, n ≤ k → arrivals rst x y f g n <+: arrivals rst x y f g k := by
      intro k hk
      induction hk with
      | refl => exact List.prefix_refl _
      | @step m hm ih => simp only [Nat.le_eq] at hm; exact ih.trans (grow m (s.2 m (by omega)))
    have inside : arrivals rst x y f g n <+: (arrivals rst x y f g k).take (log rst z k).length := by
      refine List.prefix_of_prefix_length_le (long k hk) (List.take_prefix ..) ?_
      have := (long k hk).length_le
      rw [List.length_take]; omega
    have a := (side_prefix (b := false) inside).length_le
    have b := (side_prefix (b := true) inside).length_le
    rw [arrivals_first, List.length_map] at a
    rw [arrivals_second, List.length_map] at b
    exact ⟨k, hk, a, b⟩

/-- Rules about pairs of samples give the contract of a merge for every infinite run. -/
theorem join_meets {n : Netlist} {lo top reset : Nat} {high : Bool} {x y z : Ports} (i : Inside v c a k) (f g : Expr v)
    (rank₁ : Expr r₁) (rank₂ : Expr r₂) {hf hb}
    (sh : shaped n lo top = true) (ok : (joinBlock n w₁ w₂ v reset high x y z hf hb).proper lo = true)
    (one : f.over w₁ = true) (two : g.over w₂ = true) (size : 2 * i.cells.length < 2^(c+a+2))
    (h : Ruled n reset high i.count (joinRules i w₁ w₂ f g r₁ r₂ rank₁ rank₂ reset high x y z)) :
    (joinBlock n w₁ w₂ v reset high x y z hf hb).comp.Meets (join i.cells.length i.cells.length (f.fn w₁) (g.fn w₂)) := by
  refine (Block.meets_iff sh ok).mpr fun s u => ?_
  change Join _ _ _ _ (resets reset high (trace n s u)) (chan n s u x w₁) (chan n s u y w₂) (chan n s u z v)
  have mem : ∀ {q : Fact} {m : Nat} (hm : (joinRules i w₁ w₂ f g r₁ r₂ rank₁ rank₂ reset high x y z)[m]? = some q),
      q ∈ joinRules i w₁ w₂ f g r₁ r₂ rank₁ rank₂ reset high x y z := fun hm => List.mem_of_getElem? hm
  have grow : ∀ t, Since (resets reset high (trace n s u)) t → resets reset high (trace n s u) t = false →
      (arrivals (resets reset high (trace n s u)) (chan n s u x w₁) (chan n s u y w₂) (f.fn w₁) (g.fn w₂) (t+1)).map Prod.snd =
      (arrivals (resets reset high (trace n s u)) (chan n s u x w₁) (chan n s u y w₂) (f.fn w₁) (g.fn w₂) t).map Prod.snd ++
      if (Expr.bin .or x.fire y.fire).eval (trace n s u t) = 1 then
        [(Expr.mux y.fire (g.onto y.data) (f.onto x.data)).eval (trace n s u t)] else [] := by
    intro t l e
    have never := implies_eval.mp (show (implies _ _).eval (trace n s u t) = 1 from h.since l _ (mem (m := 4) rfl))
      ((calm_eval reset high _).mpr e)
    have never : ¬ (x.fire.eval (trace n s u t) = 1 ∧ y.fire.eval (trace n s u t) = 1) :=
      fun q => inv_one.mp never (and_one.mpr q)
    rw [arrivals, ite_eq_right (by rw [e]; decide), List.map_append]
    congr 1
    simp only [Wires.pass, chan_fire, Expr.eval, Binary.apply, onto_eval one, onto_eval two, chan_data]
    rcases bit (x.fire.eval (trace n s u t)) with p | p <;> rcases bit (y.fire.eval (trace n s u t)) with q | q
    · rw [p, q]; rfl
    · rw [p, q]; rfl
    · rw [p, q]; rfl
    · exact absurd ⟨p, q⟩ never
  have flow := i.flow (s := s) (u := u) z (.bin .or x.fire y.fire) (.mux y.fire (g.onto y.data) (f.onto x.data)) size h
    (fun f m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))))
    (mem (m := 3) rfl) (fun t => (arrivals (resets reset high (trace n s u)) (chan n s u x w₁) (chan n s u y w₂) (f.fn w₁) (g.fn w₂) t).map Prod.snd)
    (fun t e => by simp only [arrivals, e, ite_true, List.map_nil]) grow
  have held : ∀ t, Since (resets reset high (trace n s u)) t → Held (resets reset high (trace n s u)) (chan n s u x w₁) t →
      Held (resets reset high (trace n s u)) (chan n s u y w₂) t → Held (resets reset high (trace n s u)) (chan n s u z v) t := by
    intro t l hx hy a b
    have cs := (calms_eval (n := n) (s := s) (u := u) t).mpr ⟨a, b⟩
    exact (holds_eval z t).mp (implies_eval.mp (implies_eval.mp (implies_eval.mp (h.since l _ (mem (m := 0) rfl)) cs)
      (held_of hx cs)) (held_of hy cs))
  refine ⟨⟨_, flow.trail held⟩, held, fun r₀ s₀ hx hy hz => ⟨?_, ?_⟩⟩
  · refine willing_of_rank r₀ hz (fun t => (rank₁.eval (trace n s u t)).toNat) fun t l v₀ e => ?_
    have cs := calms_later s₀ l
    exact patience_eval (implies_eval.mp (implies_eval.mp (implies_eval.mp (h.since (s₀.since l) _ (mem (m := 1) rfl)) cs)
      (held_of (hx t l) cs)) (held_of (hy t l) cs)) v₀ e
  · refine willing_of_rank r₀ hz (fun t => (rank₂.eval (trace n s u t)).toNat) fun t l v₀ e => ?_
    have cs := calms_later s₀ l
    exact patience_eval (implies_eval.mp (implies_eval.mp (implies_eval.mp (h.since (s₀.since l) _ (mem (m := 2) rfl)) cs)
      (held_of (hx t l) cs)) (held_of (hy t l) cs)) v₀ e

end Verilog2Lean.Compose
