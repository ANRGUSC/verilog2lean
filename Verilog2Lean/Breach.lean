import Verilog2Lean.Elastic
import Verilog2Lean.Witness

/-! # Runs that break a contract

A run lists registers of the first sample, inputs of every sample, and the pins that follow from
them. The last part is checked by a refutation, as in Witness.lean. Then the contract fails if the
listed pins alone show that a word is lost, changed or out of order, or that an offer is not held. -/

namespace Verilog2Lean.Compose
open Circuit Induct Witness

variable {α β γ : Type}

/-- The history up to cycle k depends on the cycles before k only. -/
theorem log_congr {rst rst' : Nat → Bool} {c c' : Chan α} {k : Nat} (r : ∀ t, t < k → rst t = rst' t)
    (h : ∀ t, t < k → c.fwd t = c'.fwd t ∧ c.bwd t = c'.bwd t) : log rst c k = log rst' c' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a, b⟩ := h k (by omega)
    rw [log, log, ih (fun t l => r t (by omega)) fun t l => h t (by omega), r k (by omega)]
    simp only [Wires.pass, Wires.fire, Wires.valid, Wires.ready, Wires.data, a, b]
    rfl

instance [DecidableEq α] (rst : Nat → Bool) (c : Chan α) (t : Nat) : Decidable (Held rst c t) := by unfold Held; infer_instance

/-- Pins of each sample, as listed. -/
def shownAt (seen : List (List Row)) (t : Nat) : Env := env (seen.getD t [])

/-- That the pins have the listed values. -/
def sights (seen : List (List Row)) : List Fact :=
  (List.range seen.length).flatMap fun t => (seen.getD t []).map (Row.says t)

/-- Every sample lists every pin. -/
def lists (seen : List (List Row)) (pins : List (Nat × Nat)) : Bool :=
  seen.all fun rows => pins.all fun p => rows.any fun r => r.id == p.2 && r.width == p.1 && value rows r.id == r.value

theorem sights_agree {n : Netlist} {s : Env} {u : Nat → Env} {k : Nat} {seen : List (List Row)} {pins : List (Nat × Nat)}
    (all : lists seen pins = true) (h : ∀ q ∈ sights seen, q.Holds k (from_ n s u 0)) {t : Nat} (l : t < seen.length) :
    Agree pins (trace n s u t) (shownAt seen t) := by
  intro p hp
  have m : seen.getD t [] ∈ seen := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem l]; exact List.getElem_mem l
  obtain ⟨w, i⟩ := p
  obtain ⟨r, mr, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp all _ m) (w, i) hp)
  simp only [Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨rfl, rfl⟩, e⟩ := e
  have a := h (r.says t) (List.mem_flatMap.mpr ⟨t, List.mem_range.mpr l, List.mem_map_of_mem mr⟩)
  have a := Queue.eq_eval.mp (show (Expr.cmp .eq _ _).eval (from_ n s u 0 t) = 1 from a)
  simp only [from_, Nat.zero_add, Expr.eval] at a
  rw [shownAt, env, e]; exact a

/-- What a list of pins shows of a stream. -/
abbrev seenChan (seen : List (List Row)) (p : Ports) (w : Nat) : Chan (BitVec w) := (p.plug w).wires (shownAt seen)

def Ports.pins (p : Ports) (w : Nat) : List (Nat × Nat) := [(1, p.valid), (w, p.data), (1, p.ready)]

section
variable {n : Netlist} {s : Env} {u : Nat → Env} {seen : List (List Row)} {w v w₁ w₂ reset : Nat} {high : Bool}

theorem seen_chan {p : Ports} {pins : List (Nat × Nat)} (sub : ∀ q ∈ p.pins w, q ∈ pins)
    (h : ∀ t, t < seen.length → Agree pins (trace n s u t) (shownAt seen t)) {t : Nat} (l : t < seen.length) :
    (chan n s u p w).fwd t = (seenChan seen p w).fwd t ∧ (chan n s u p w).bwd t = (seenChan seen p w).bwd t := by
  constructor
  · refine (p.plug w).fwd.same fun q m => h t l q (sub q ?_)
    simp only [Ports.plug, Plug.stream, Half.word, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl <;> simp [Ports.pins]
  · refine (p.plug w).bwd.same fun q m => h t l q (sub q ?_)
    simp only [Ports.plug, Plug.stream, Half.bit, List.mem_cons, List.not_mem_nil, or_false] at m
    subst m; simp [Ports.pins]

theorem seen_reset {pins : List (Nat × Nat)} (sub : (1, reset) ∈ pins)
    (h : ∀ t, t < seen.length → Agree pins (trace n s u t) (shownAt seen t)) {t : Nat} (l : t < seen.length) :
    resets reset high (trace n s u) t = resets reset high (shownAt seen) t := by
  rw [resets, resets, h t l _ sub]

theorem seen_since {rst rst' : Nat → Bool} {k : Nat} (r : ∀ t, t < k → rst t = rst' t) (h : ((List.range k).any rst') = true) : Since rst k := by
  obtain ⟨t, m, e⟩ := List.any_eq_true.mp h
  exact ⟨t, List.mem_range.mp m, (r t (List.mem_range.mp m)).trans e⟩

theorem seen_held {rst rst' : Nat → Bool} {c c' : Chan α} {t : Nat} (r : rst t = rst' t ∧ rst (t+1) = rst' (t+1))
    (h : c.fwd t = c'.fwd t ∧ c.bwd t = c'.bwd t) (h' : c.fwd (t+1) = c'.fwd (t+1) ∧ c.bwd (t+1) = c'.bwd (t+1)) : Held rst c t ↔ Held rst' c' t := by
  simp only [Held, Wires.valid, Wires.ready, Wires.data, r.1, r.2, h.1, h.2, h'.1]

/-- All pins of a block with one input stream. -/
def stagePins (w v reset : Nat) (x y : Ports) : List (Nat × Nat) := (1, reset) :: (x.pins w ++ y.pins v)
def joinPins (w₁ w₂ v reset : Nat) (x y z : Ports) : List (Nat × Nat) := (1, reset) :: (x.pins w₁ ++ (y.pins w₂ ++ z.pins v))

/-- The listed run loses, changes, repeats or moves a word. -/
def Disorder (seen : List (List Row)) (w v reset : Nat) (high : Bool) (f : BitVec w → BitVec v) (x y : Ports) : Prop :=
  ((List.range seen.length).any (resets reset high (shownAt seen))) = true ∧
  ((log (resets reset high (shownAt seen)) (seenChan seen y v) seen.length).isPrefixOf
    ((log (resets reset high (shownAt seen)) (seenChan seen x w) seen.length).map f)) = false

/-- In its last two samples the listed run drops an offer, although the senders hold theirs. -/
def Dropped (seen : List (List Row)) (reset : Nat) (high : Bool) (into : List (Ports × Nat)) (z : Ports) (v : Nat) : Prop :=
  2 ≤ seen.length ∧ ((List.range (seen.length-2)).any (resets reset high (shownAt seen))) = true ∧
  (∀ p ∈ into, Held (resets reset high (shownAt seen)) (seenChan seen p.1 p.2) (seen.length-2)) ∧
  ¬ Held (resets reset high (shownAt seen)) (seenChan seen z v) (seen.length-2)

instance (f : BitVec w → BitVec v) (x y : Ports) : Decidable (Disorder seen w v reset high f x y) := by unfold Disorder; infer_instance
instance (into : List (Ports × Nat)) (z : Ports) : Decidable (Dropped seen reset high into z v) := by unfold Dropped; infer_instance

theorem no_stage {f : BitVec w → BitVec v} {x y : Ports}
    (h : ∀ t, t < seen.length → Agree (stagePins w v reset x y) (trace n s u t) (shownAt seen t))
    (bad : Disorder seen w v reset high f x y ∨ Dropped seen reset high [(x, w)] y v) (cap : Nat) :
    ¬ Stage cap f (resets reset high (trace n s u)) (chan n s u x w) (chan n s u y v) := by
  intro st
  have r := fun t (l : t < seen.length) => seen_reset (high := high) (reset := reset) (by simp [stagePins]) h l
  have hx := fun t (l : t < seen.length) => seen_chan (p := x) (w := w) (by intro q m; simp [stagePins, m]) h l
  have hy := fun t (l : t < seen.length) => seen_chan (p := y) (w := v) (by intro q m; simp [stagePins, m]) h l
  rcases bad with ⟨a, b⟩ | ⟨two, a, b, c⟩
  · have o := st.order _ (seen_since r a)
    rw [log_congr r hx, log_congr r hy, ← List.isPrefixOf_iff_prefix, b] at o
    cases o
  · have two' : seen.length - 2 + 1 < seen.length := by omega
    have one : seen.length - 2 < seen.length := by omega
    have hr := And.intro (r _ one) (r _ two')
    refine c ((seen_held hr (hy _ one) (hy _ two')).mp (st.held _ (seen_since (fun t l => r t (by omega)) a) ?_))
    exact (seen_held hr (hx _ one) (hx _ two')).mpr (b (x, w) (by simp))

/-- Whether a list is made of beginnings of two others. -/
def mingles [DecidableEq γ] (xs ys : List γ) : List γ → Bool
  | [] => true
  | z :: zs => (match xs with | x :: xs => x == z && mingles xs ys zs | [] => false) ||
      (match ys with | y :: ys => y == z && mingles xs ys zs | [] => false)

theorem mingles_of [DecidableEq γ] (L : List (Bool × γ)) (xs ys : List γ) (a : side false L <+: xs) (b : side true L <+: ys) :
    mingles xs ys (L.map Prod.snd) = true := by
  induction L generalizing xs ys with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨d, z⟩ := p
    rw [List.map_cons, mingles.eq_def]
    simp only [Bool.or_eq_true]
    cases d with
    | false =>
      left
      have e : side false ((false, z) :: L) = z :: side false L := by simp [side]
      rw [e] at a
      obtain ⟨r, rfl⟩ := a
      have b' : side true L <+: ys := by simpa [side] using b
      simp only [List.cons_append, beq_self_eq_true, Bool.true_and]
      exact ih _ _ (List.prefix_append ..) b'
    | true =>
      right
      have e : side true ((true, z) :: L) = z :: side true L := by simp [side]
      rw [e] at b
      obtain ⟨r, rfl⟩ := b
      have a' : side false L <+: xs := by simpa [side] using a
      simp only [List.cons_append, beq_self_eq_true, Bool.true_and]
      exact ih _ _ a' (List.prefix_append ..)

def Jumbled (seen : List (List Row)) (w₁ w₂ v reset : Nat) (high : Bool) (f : BitVec w₁ → BitVec v) (g : BitVec w₂ → BitVec v) (x y z : Ports) : Prop :=
  ((List.range seen.length).any (resets reset high (shownAt seen))) = true ∧
  mingles ((log (resets reset high (shownAt seen)) (seenChan seen x w₁) seen.length).map f)
    ((log (resets reset high (shownAt seen)) (seenChan seen y w₂) seen.length).map g)
    (log (resets reset high (shownAt seen)) (seenChan seen z v) seen.length) = false

instance (f : BitVec w₁ → BitVec v) (g : BitVec w₂ → BitVec v) (x y z : Ports) : Decidable (Jumbled seen w₁ w₂ v reset high f g x y z) := by
  unfold Jumbled; infer_instance

theorem no_join {f : BitVec w₁ → BitVec v} {g : BitVec w₂ → BitVec v} {x y z : Ports}
    (h : ∀ t, t < seen.length → Agree (joinPins w₁ w₂ v reset x y z) (trace n s u t) (shownAt seen t))
    (bad : Jumbled seen w₁ w₂ v reset high f g x y z ∨ Dropped seen reset high [(x, w₁), (y, w₂)] z v) (c d : Nat) :
    ¬ Join c d f g (resets reset high (trace n s u)) (chan n s u x w₁) (chan n s u y w₂) (chan n s u z v) := by
  intro st
  have r := fun t (l : t < seen.length) => seen_reset (high := high) (reset := reset) (by simp [joinPins]) h l
  have hx := fun t (l : t < seen.length) => seen_chan (p := x) (w := w₁) (by intro q m; simp [joinPins, m]) h l
  have hy := fun t (l : t < seen.length) => seen_chan (p := y) (w := w₂) (by intro q m; simp [joinPins, m]) h l
  have hz := fun t (l : t < seen.length) => seen_chan (p := z) (w := v) (by intro q m; simp [joinPins, m]) h l
  rcases bad with ⟨a, b⟩ | ⟨two, a, b, c⟩
  · obtain ⟨⟨L, T⟩, -, -⟩ := st
    have since := seen_since r a
    have m := mingles_of (L seen.length) _ _ (T.first _ since) (T.second _ since)
    rw [T.whole _ since, log_congr r hx, log_congr r hy, log_congr r hz, b] at m
    cases m
  · have two' : seen.length - 2 + 1 < seen.length := by omega
    have one : seen.length - 2 < seen.length := by omega
    have hr := And.intro (r _ one) (r _ two')
    refine c ((seen_held hr (hz _ one) (hz _ two')).mp (st.held _ (seen_since (fun t l => r t (by omega)) a) ?_ ?_))
    · exact (seen_held hr (hx _ one) (hx _ two')).mpr (b (x, w₁) (by simp))
    · exact (seen_held hr (hy _ one) (hy _ two')).mpr (b (y, w₂) (by simp))

end

/-- The checked run is one of the circuit, and shows the listed pins. -/
theorem run_agrees {n : Netlist} {lo top : Nat} {r : Witness.Run} {p : Proof} {seen : List (List Row)} {pins : List (Nat × Nat)}
    (sh : shaped n lo top = true) (ok : r.proper n lo = true) (given : check n p r.facts (sights seen) = true) (all : lists seen pins = true) :
    ∀ t, t < seen.length → Agree pins (trace n r.s r.u t) (shownAt seen t) :=
  fun _ l => sights_agree all (check_sound sh given r.s r.u 0 (r.shows sh ok _)) l

end Verilog2Lean.Compose
