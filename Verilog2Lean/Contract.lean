import Std

/-! # Contracts for blocks that pass words along

Two blocks meet at an interface. Some of its wires run forward, others backward.
In a stream, `valid` and `data` run forward and `ready` runs backward, and a word
passes in each cycle in which `valid` and `ready` are both high.

`Stage` is the contract of a block with one input stream and one output stream, `Join`
that of a block that merges two. Both speak only about the wires at the interfaces, in
every cycle of an infinite run. They say nothing about registers. `Stage.trans`,
`Join.pre` and `Join.post` derive the contract of a system from those of its blocks. -/

namespace Verilog2Lean.Compose

/-- Types of the wires that run forward and backward. -/
structure Iface where
  fwd : Type
  bwd : Type

/-- The values of an interface in every cycle. -/
structure Wires (A : Iface) where
  fwd : Nat → A.fwd
  bwd : Nat → A.bwd

/-- `valid` with `data` forward, `ready` backward. -/
abbrev Stream (α : Type) : Iface := ⟨Bool × α, Bool⟩
abbrev Chan (α : Type) := Wires (Stream α)

variable {α β γ δ : Type}

def Wires.valid (c : Chan α) (t : Nat) : Bool := (c.fwd t).1
def Wires.data (c : Chan α) (t : Nat) : α := (c.fwd t).2
def Wires.ready (c : Chan α) (t : Nat) : Bool := c.bwd t
/-- A word passes. -/
def Wires.fire (c : Chan α) (t : Nat) : Bool := c.valid t && c.ready t
/-- The word that passes in cycle t, if any. -/
def Wires.pass (c : Chan α) (t : Nat) : List α := if c.fire t then [c.data t] else []

/-! ## Reset and history -/

/-- The words that have passed before cycle t, since the last cycle with an active reset.
A word offered during a reset does not count. -/
def log (rst : Nat → Bool) (c : Chan α) : Nat → List α
  | 0 => []
  | t+1 => if rst t then [] else log rst c t ++ c.pass t

/-- Some earlier cycle had an active reset. Before that the registers hold anything. -/
def Since (rst : Nat → Bool) (t : Nat) : Prop := ∃ r, r < t ∧ rst r = true

/-- Cycle r has the last active reset. -/
def Settled (rst : Nat → Bool) (r : Nat) : Prop := rst r = true ∧ ∀ k, r < k → rst k = false

/-- A word offered in cycle t and not taken is still offered, unchanged, in the next cycle.
A reset in either cycle lifts the duty. -/
def Held (rst : Nat → Bool) (c : Chan α) (t : Nat) : Prop :=
  rst t = false → rst (t+1) = false → c.valid t = true → c.ready t = false →
    c.valid (t+1) = true ∧ c.data (t+1) = c.data t

/-- The receiver does not refuse forever: again and again there is a cycle in which
it takes the word on offer, or no word is on offer. No bound on the gaps. -/
def Willing (c : Chan α) : Prop := ∀ t, ∃ k, t ≤ k ∧ (c.valid k = true → c.ready k = true)

theorem Settled.since {rst : Nat → Bool} {r t : Nat} (h : Settled rst r) (l : r < t) : Since rst t := ⟨r, l, h.1⟩

theorem Since.succ {rst : Nat → Bool} {t : Nat} (h : Since rst t) : Since rst (t+1) := by
  obtain ⟨r, l, e⟩ := h; exact ⟨r, by omega, e⟩

theorem since_succ {rst : Nat → Bool} {t : Nat} : Since rst (t+1) ↔ Since rst t ∨ rst t = true := by
  constructor
  · rintro ⟨r, l, e⟩
    by_cases h : r = t
    · exact .inr (h ▸ e)
    · exact .inl ⟨r, by omega, e⟩
  · rintro (h | h)
    · exact h.succ
    · exact ⟨t, by omega, h⟩

theorem log_reset {rst : Nat → Bool} (c : Chan α) {t : Nat} (h : rst t = true) : log rst c (t+1) = [] := by
  rw [log, ite_eq_left h]

theorem log_step {rst : Nat → Bool} (c : Chan α) {t : Nat} (h : rst t = false) :
    log rst c (t+1) = log rst c t ++ c.pass t := by
  rw [log, ite_eq_right (by rw [h]; decide)]

/-- Without a reset in between, the history only grows. -/
theorem log_mono {rst : Nat → Bool} (c : Chan α) {m n : Nat} (h : m ≤ n) (calm : ∀ k, m ≤ k → k < n → rst k = false) :
    log rst c m <+: log rst c n := by
  induction n with
  | zero => obtain rfl : m = 0 := by omega
            exact List.prefix_refl _
  | succ n ih =>
    by_cases e : m = n+1
    · subst e; exact List.prefix_refl _
    · rw [log_step c (calm n (by omega) (by omega))]
      exact (ih (by omega) fun k a b => calm k a (by omega)).trans (List.prefix_append ..)

theorem Settled.mono {rst : Nat → Bool} {r m n : Nat} (s : Settled rst r) (c : Chan α) (l : r < m) (h : m ≤ n) :
    log rst c m <+: log rst c n := log_mono c h fun k a _ => s.2 k (by omega)

/-- What a sender offers and holds is taken, if the receiver is willing. -/
theorem taken {rst : Nat → Bool} {c : Chan α} {r t : Nat} (s : Settled rst r) (l : r < t)
    (held : ∀ k, r < k → Held rst c k) (will : Willing c) (v : c.valid t = true) :
    ∃ k, t ≤ k ∧ c.fire k = true ∧ c.data k = c.data t := by
  obtain ⟨k, hk, w⟩ := will t
  have go : ∀ d, (∃ k, t ≤ k ∧ c.fire k = true ∧ c.data k = c.data t) ∨
      (c.valid (t+d) = true ∧ c.data (t+d) = c.data t) := by
    intro d
    induction d with
    | zero => exact .inr ⟨v, rfl⟩
    | succ d ih =>
      rcases ih with ih | ⟨a, b⟩
      · exact .inl ih
      cases e : c.ready (t+d) with
      | true => exact .inl ⟨t+d, by omega, by simp [Wires.fire, a, e], b⟩
      | false =>
        have := held (t+d) (by omega) (s.2 _ (by omega)) (s.2 _ (by omega)) a e
        exact .inr ⟨this.1, this.2.trans b⟩
  rcases go (k-t) with h | ⟨a, b⟩
  · exact h
  · rw [show t + (k-t) = k by omega] at a b
    exact ⟨k, hk, by simp [Wires.fire, a, w a], b⟩

/-! ## One stream in, one stream out -/

/-- The contract of a block, or of a whole chain of blocks, that applies `f` to each word
and has room for at most `cap` words. -/
structure Stage (cap : Nat) (f : α → β) (rst : Nat → Bool) (x : Chan α) (y : Chan β) : Prop where
  /-- What left is the beginning of what entered: no word is lost, repeated, changed or moved. -/
  order : ∀ t, Since rst t → log rst y t <+: (log rst x t).map f
  /-- At most `cap` words are inside. -/
  bounded : ∀ t, Since rst t → (log rst x t).length ≤ (log rst y t).length + cap
  /-- The block holds its offer, if its sender does in the same cycle. -/
  held : ∀ t, Since rst t → Held rst x t → Held rst y t
  /-- With a willing receiver, the block is a willing receiver itself. -/
  accepts : ∀ r, Settled rst r → (∀ t, r < t → Held rst x t) → Willing y → Willing x
  /-- With a willing receiver, as many words leave as have entered at any time. -/
  delivers : ∀ r, Settled rst r → (∀ t, r < t → Held rst x t) → Willing y →
    ∀ n, r < n → ∃ k, n ≤ k ∧ (log rst x n).length ≤ (log rst y k).length

namespace Stage
variable {c d : Nat} {f : α → β} {g : β → γ} {rst : Nat → Bool} {x : Chan α} {y : Chan β} {z : Chan γ}

/-- Two blocks in a row meet the contract of one block. -/
theorem trans (a : Stage c f rst x y) (b : Stage d g rst y z) : Stage (c+d) (g ∘ f) rst x z where
  order t s := by
    rw [← List.map_map]
    exact (b.order t s).trans ((a.order t s).map g)
  bounded t s := by have := a.bounded t s; have := b.bounded t s; omega
  held t s h := b.held t s (a.held t s h)
  accepts r s h w := a.accepts r s h (b.accepts r s (fun t l => a.held t (s.since l) (h t l)) w)
  delivers r s h w n l := by
    have hy := fun t l => a.held t (s.since l) (h t l)
    obtain ⟨k, hk, a'⟩ := a.delivers r s h (b.accepts r s hy w) n l
    obtain ⟨m, hm, b'⟩ := b.delivers r s hy w k (by omega)
    exact ⟨m, by omega, by omega⟩

/-- A wire. -/
theorem refl (rst : Nat → Bool) (x : Chan α) : Stage 0 id rst x x where
  order _ _ := by rw [List.map_id]; exact List.prefix_refl _
  bounded _ _ := by omega
  held _ _ h := h
  accepts _ _ _ w := w
  delivers _ _ _ _ n _ := ⟨n, Nat.le_refl _, Nat.le_refl _⟩

theorem weaken {c' : Nat} (a : Stage c f rst x y) (h : c ≤ c') : Stage c' f rst x y :=
  { a with bounded := fun t s => by have := a.bounded t s; omega }

/-- Every word that has entered leaves some day, with all words before it and in their order. -/
theorem eventually (a : Stage c f rst x y) {r : Nat} (s : Settled rst r) (h : ∀ t, r < t → Held rst x t)
    (w : Willing y) {n : Nat} (l : r < n) : ∃ k, n ≤ k ∧ (log rst x n).map f <+: log rst y k := by
  obtain ⟨k, hk, e⟩ := a.delivers r s h w n l
  refine ⟨k, hk, List.prefix_of_prefix_length_le ((s.mono x l hk).map f) (a.order k (s.since (by omega))) ?_⟩
  simpa using e

/-- Every word that the sender offers enters, and leaves some day as `f` of it. -/
theorem response (a : Stage c f rst x y) {r : Nat} (s : Settled rst r) (h : ∀ t, r < t → Held rst x t)
    (w : Willing y) {n : Nat} (l : r < n) (v : x.valid n = true) :
    ∃ m k, n ≤ m ∧ m < k ∧ x.fire m = true ∧ x.data m = x.data n ∧
      (log rst y k)[(log rst x m).length]? = some (f (x.data n)) := by
  obtain ⟨m, hm, e, d⟩ := taken s l h (a.accepts r s h w) v
  obtain ⟨k, hk, p⟩ := a.eventually s h w (n := m+1) (by omega)
  refine ⟨m, k, hm, by omega, e, d, ?_⟩
  obtain ⟨rest, p⟩ := p
  rw [← p, log_step x (s.2 m (by omega)), Wires.pass, ite_eq_left e, d]
  simp

end Stage

/-! ## Two streams in, one stream out -/

/-- The words of one source in a history whose words carry their source. -/
def side (b : Bool) (l : List (Bool × γ)) : List γ := (l.filter fun p => p.1 == b).map Prod.snd

theorem side_append (b : Bool) (l m : List (Bool × γ)) : side b (l ++ m) = side b l ++ side b m := by simp [side]
theorem side_prefix {b : Bool} {l m : List (Bool × γ)} (h : l <+: m) : side b l <+: side b m := by
  obtain ⟨r, rfl⟩ := h; rw [side_append]; exact List.prefix_append ..

theorem side_map (b : Bool) (g : γ → δ) (l : List (Bool × γ)) : side b (l.map (Prod.map id g)) = (side b l).map g := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [side, side] at ih ⊢
    rw [List.map_cons, List.filter_cons, List.filter_cons]
    by_cases h : p.1 == b
    · simp [h, ih]
    · simp [h, ih]

theorem side_length (l : List (Bool × γ)) : (side false l).length + (side true l).length = l.length := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨b, v⟩ := p
    rw [side, side] at ih ⊢
    cases b <;> simp at ih ⊢ <;> omega

theorem side_drop (b : Bool) (l : List (Bool × γ)) (n : Nat) :
    (side b l).length ≤ (side b (l.take n)).length + (l.length - n) := by
  have h : side b l = side b (l.take n) ++ side b (l.drop n) := by rw [← side_append, List.take_append_drop]
  have k : (side b (l.drop n)).length ≤ (l.drop n).length := by
    rw [side, List.length_map]; exact List.length_filter_le ..
  rw [List.length_drop] at k
  rw [h, List.length_append]; omega

/-- `L t` lists the words that have left before cycle t, each with its source: `false` for the
first and `true` for the second. The words of each source are a beginning of what it sent. -/
structure Trail (c d : Nat) (f : α → γ) (g : β → γ) (rst : Nat → Bool) (x : Chan α) (y : Chan β) (z : Chan γ)
    (L : Nat → List (Bool × γ)) : Prop where
  whole : ∀ t, Since rst t → (L t).map Prod.snd = log rst z t
  first : ∀ t, Since rst t → side false (L t) <+: (log rst x t).map f
  second : ∀ t, Since rst t → side true (L t) <+: (log rst y t).map g
  room₁ : ∀ t, Since rst t → (log rst x t).length ≤ (side false (L t)).length + c
  room₂ : ∀ t, Since rst t → (log rst y t).length ≤ (side true (L t)).length + d
  /-- The past does not change, sources included. -/
  grows : ∀ t, Since rst t → rst t = false → L t <+: L (t+1)
  delivers : ∀ r, Settled rst r → (∀ t, r < t → Held rst x t) → (∀ t, r < t → Held rst y t) → Willing z →
    ∀ n, r < n → ∃ k, n ≤ k ∧ (log rst x n).length ≤ (side false (L k)).length ∧
      (log rst y n).length ≤ (side true (L k)).length

/-- The contract of a block, or of a system, that merges two streams. It applies `f` to the
words of the first and `g` to those of the second, and holds at most `c` and `d` words of them.
No source waits forever, whatever the other one does. -/
structure Join (c d : Nat) (f : α → γ) (g : β → γ) (rst : Nat → Bool) (x : Chan α) (y : Chan β) (z : Chan γ) : Prop where
  trail : ∃ L, Trail c d f g rst x y z L
  held : ∀ t, Since rst t → Held rst x t → Held rst y t → Held rst z t
  accepts : ∀ r, Settled rst r → (∀ t, r < t → Held rst x t) → (∀ t, r < t → Held rst y t) → Willing z →
    Willing x ∧ Willing y

namespace Join
variable {c d e : Nat} {rst : Nat → Bool} {x : Chan α} {y : Chan β} {z : Chan γ}
  {f : α → γ} {g : β → γ}

/-- A block behind the merge. -/
theorem post {h : γ → δ} {w : Chan δ} (a : Join c d f g rst x y z) (b : Stage e h rst z w) :
    Join (c+e) (d+e) (h ∘ f) (h ∘ g) rst x y w := by
  obtain ⟨⟨L, T⟩, held, accepts⟩ := a
  refine ⟨⟨fun t => ((L t).take (log rst w t).length).map (Prod.map id h), ?_⟩, ?_, ?_⟩
  · have size : ∀ t, Since rst t → (L t).length = (log rst z t).length := fun t s => by
      rw [← T.whole t s, List.length_map]
    constructor
    · intro t s
      have p := b.order t s
      rw [List.map_map, show (Prod.snd ∘ Prod.map id h : Bool × γ → δ) = h ∘ Prod.snd from rfl, ← List.map_map,
        List.map_take, List.map_take, T.whole t s]
      exact (List.prefix_iff_eq_take.mp p).symm
    · intro t s
      rw [side_map, ← List.map_map]
      exact ((side_prefix (List.take_prefix ..)).trans (T.first t s)).map h
    · intro t s
      rw [side_map, ← List.map_map]
      exact ((side_prefix (List.take_prefix ..)).trans (T.second t s)).map h
    · intro t s
      have := T.room₁ t s; have := b.bounded t s; have := size t s
      have := side_drop false (L t) (log rst w t).length
      rw [side_map, List.length_map]; omega
    · intro t s
      have := T.room₂ t s; have := b.bounded t s; have := size t s
      have := side_drop true (L t) (log rst w t).length
      rw [side_map, List.length_map]; omega
    · intro t s calm
      apply List.IsPrefix.map
      have a := T.grows t s calm
      have m := (log_mono (rst := rst) w (show t ≤ t+1 by omega) fun k a b => by
        rw [show k = t by omega]; exact calm).length_le
      have := (b.order t s).length_le
      rw [List.length_map] at this
      apply List.prefix_of_prefix_length_le ((List.take_prefix ..).trans a) (List.take_prefix ..)
      have l := a.length_le
      have := size t s
      simp only [List.length_take]
      omega
    · intro r s hx hy hw n l
      have hz := fun t l => held t (s.since l) (hx t l) (hy t l)
      obtain ⟨k, hk, p, q⟩ := T.delivers r s hx hy (b.accepts r s hz hw) n l
      obtain ⟨m, hm, o⟩ := b.delivers r s hz hw k (by omega)
      have long : ∀ i, k ≤ i → L k <+: L i := by
        intro i hi
        induction hi with
        | refl => exact List.prefix_refl _
        | step hi ih => exact ih.trans (T.grows _ (s.since (by simp at hi; omega)) (s.2 _ (by simp at hi; omega)))
      have inside : L k <+: (L m).take (log rst w m).length := by
        refine List.prefix_of_prefix_length_le (long m hm) (List.take_prefix ..) ?_
        have := (long m hm).length_le
        have := size k (s.since (by omega))
        rw [List.length_take]; omega
      refine ⟨m, by omega, ?_, ?_⟩
      · rw [side_map, List.length_map]; exact Nat.le_trans p (side_prefix inside).length_le
      · rw [side_map, List.length_map]; exact Nat.le_trans q (side_prefix inside).length_le
  · exact fun t s hx hy => b.held t s (held t s hx hy)
  · exact fun r s hx hy hw => accepts r s hx hy (b.accepts r s (fun t l => held t (s.since l) (hx t l) (hy t l)) hw)

/-- Blocks in front of the merge. -/
theorem pre {α' β' : Type} {c' d' : Nat} {f' : α' → α} {g' : β' → β} {x' : Chan α'} {y' : Chan β'}
    (p : Stage c' f' rst x' x) (q : Stage d' g' rst y' y) (a : Join c d f g rst x y z) :
    Join (c'+c) (d'+d) (f ∘ f') (g ∘ g') rst x' y' z := by
  obtain ⟨⟨L, T⟩, held, accepts⟩ := a
  refine ⟨⟨L, ?_⟩, ?_, ?_⟩
  · constructor
    · exact T.whole
    · intro t s; rw [← List.map_map]; exact (T.first t s).trans ((p.order t s).map f)
    · intro t s; rw [← List.map_map]; exact (T.second t s).trans ((q.order t s).map g)
    · intro t s; have := T.room₁ t s; have := p.bounded t s; omega
    · intro t s; have := T.room₂ t s; have := q.bounded t s; omega
    · exact T.grows
    · intro r s hx hy hz n l
      have hx' := fun t l => p.held t (s.since l) (hx t l)
      have hy' := fun t l => q.held t (s.since l) (hy t l)
      obtain ⟨wx, wy⟩ := accepts r s hx' hy' hz
      obtain ⟨k, hk, a⟩ := p.delivers r s hx wx n l
      obtain ⟨m, hm, b⟩ := q.delivers r s hy wy n l
      obtain ⟨o, ho, u, v⟩ := T.delivers r s hx' hy' hz (max k m) (by omega)
      have i := (s.mono x (show r < k by omega) (Nat.le_max_left k m)).length_le
      have j := (s.mono y (show r < m by omega) (Nat.le_max_right k m)).length_le
      exact ⟨o, by omega, by omega, by omega⟩
  · exact fun t s hx hy => held t s (p.held t s hx) (q.held t s hy)
  · intro r s hx hy hz
    obtain ⟨wx, wy⟩ := accepts r s (fun t l => p.held t (s.since l) (hx t l)) (fun t l => q.held t (s.since l) (hy t l)) hz
    exact ⟨p.accepts r s hx wx, q.accepts r s hy wy⟩

/-- No word appears from nowhere: the words that left are those of both sources together. -/
theorem total (a : Join c d f g rst x y z) {t : Nat} (s : Since rst t) :
    (log rst z t).length ≤ (log rst x t).length + (log rst y t).length ∧
    (log rst x t).length + (log rst y t).length ≤ (log rst z t).length + (c + d) := by
  obtain ⟨⟨L, T⟩, -, -⟩ := a
  have := side_length (L t)
  have := (T.first t s).length_le; have := (T.second t s).length_le
  have := T.room₁ t s; have := T.room₂ t s
  have := congrArg List.length (T.whole t s)
  simp only [List.length_map] at *
  omega

/-- Every word that a source has sent by cycle n leaves some day, in the order of that source. -/
theorem eventually (a : Join c d f g rst x y z) {r : Nat} (s : Settled rst r) (hx : ∀ t, r < t → Held rst x t)
    (hy : ∀ t, r < t → Held rst y t) (w : Willing z) {n : Nat} (l : r < n) :
    ∃ k L, n ≤ k ∧ L.map Prod.snd = log rst z k ∧ (log rst x n).map f <+: side false L ∧
      (log rst y n).map g <+: side true L ∧ side false L <+: (log rst x k).map f ∧ side true L <+: (log rst y k).map g := by
  obtain ⟨⟨L, T⟩, -, -⟩ := a
  obtain ⟨k, hk, p, q⟩ := T.delivers r s hx hy w n l
  have sk : Since rst k := s.since (by omega)
  refine ⟨k, L k, hk, T.whole k sk, ?_, ?_, T.first k sk, T.second k sk⟩
  · exact List.prefix_of_prefix_length_le ((s.mono x l hk).map f) (T.first k sk) (by simpa using p)
  · exact List.prefix_of_prefix_length_le ((s.mono y l hk).map g) (T.second k sk) (by simpa using q)

end Join
end Verilog2Lean.Compose
