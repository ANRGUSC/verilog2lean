import Verilog2Lean.Blast
import Verilog2Lean.Sweep

/-!
Facts about a few consecutive cycles, proved from a solver's refutation.

`view` shows all wires of one sample in one environment: inputs, registers,
gates and outputs by number. `check` unrolls the marked part of a circuit over
a window of cycles, adds the given facts and the negated goals, and verifies
a refutation of the resulting clauses. A marked wire is defined by its
circuit expression. Any other wire that a listed expression reads must be
declared free, which covers every value it can have.
-/
namespace Verilog2Lean.Induct
open Circuit Refute Blast
open Sweep (run ordered under reads run_frame run_fixed eval_under eval_reads loaded results)

abbrev Table := Trie (Nat × Bits)

/-! ## One sample -/

/-- Inputs and state, before any gate. -/
def ports (n : Netlist) (s u : Env) : Env :=
  install (n.next.map Binding.source) u (fun _ r => (s r.width r.id).toNat)

/-- Every wire of one sample. -/
def view (n : Netlist) (s u : Env) : Env := run n.outputs (run n.gates (ports n s u))

/-- The sample of cycle t. -/
def trace (n : Netlist) (s : Env) (u : Nat → Env) (t : Nat) : Env :=
  view n (n.compiledStateAt s u t) (u t)

/-- Numbers of the first gate and the first output, and their order. -/
structure Shape (n : Netlist) (lo top : Nat) : Prop where
  gates : ordered lo n.gates = true
  outputs : ordered top n.outputs = true
  below : ∀ g ∈ n.gates, g.id < top
  registers : ∀ r ∈ n.next, r.id < lo ∧ under top r.rhs = true
  first : lo ≤ top
  unique : (n.next.map (·.id)).Nodup
  apart : ∀ o ∈ n.outputs, ∀ p ∈ reads o.rhs, p.2 < top ∨ ∀ x ∈ n.outputs, x.id ≠ p.2

/-- No number occurs twice, and none is in the table. -/
noncomputable def distinct (bs : List Binding) : Trie Unit → Bool :=
  @List.rec Binding (fun _ => Trie Unit → Bool) (fun _ => true)
    (fun b _ ih seen => @Option.rec Unit (fun _ => Bool) (ih (seen.store b.id ())) (fun _ => false) (seen.find b.id)) bs

noncomputable def shaped (n : Netlist) (lo top : Nat) : Bool :=
  ordered lo n.gates && ordered top n.outputs && n.gates.all (fun g => decide (g.id < top)) &&
  n.next.all (fun r => decide (r.id < lo) && under top r.rhs) && decide (lo ≤ top) && distinct n.next .empty &&
  n.outputs.all (fun o => (reads o.rhs).all fun p => decide (p.2 < top) || n.outputs.all (fun x => x.id != p.2))

theorem distinct_nodup {bs : List Binding} {seen : Trie Unit} (h : distinct bs seen = true) :
    (∀ b ∈ bs, seen.get b.id = none) ∧ (bs.map (·.id)).Nodup := by
  induction bs generalizing seen with
  | nil => exact ⟨fun _ h => (by cases h), List.nodup_nil⟩
  | cons b bs ih =>
    change @Option.rec Unit (fun _ => Bool) (distinct bs (seen.store b.id ())) (fun _ => false) (seen.find b.id) = true at h
    rw [Trie.find_eq] at h
    cases free : seen.get b.id with
    | some x => rw [free] at h; cases h
    | none =>
      rw [free] at h
      obtain ⟨a, n⟩ := ih h
      have apart : ∀ x ∈ bs, x.id ≠ b.id ∧ seen.get x.id = none := by
        intro x hx
        have := a x hx
        rw [Trie.store_eq, Trie.get_put] at this
        split at this
        · cases this
        · next ne => exact ⟨fun e => ne e.symm, this⟩
      constructor
      · intro x hx
        rcases List.mem_cons.mp hx with e | e
        · subst e; exact free
        · exact (apart x e).2
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun inside => ?_, n⟩
        obtain ⟨x, hx, e⟩ := List.mem_map.mp inside
        exact (apart x hx).1 e

theorem ordered_nodup {bs : List Binding} {l : Nat} (h : ordered l bs = true) :
    (∀ b ∈ bs, l ≤ b.id) ∧ (bs.map (·.id)).Nodup := by
  induction bs generalizing l with
  | nil => simp
  | cons r rs ih =>
    simp only [ordered, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b⟩ := ih h.2
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with e | e
      · subst e; exact h.1.1
      · have := a x e; omega
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨fun inside => ?_, b⟩
      obtain ⟨x, hx, e⟩ := List.mem_map.mp inside
      have := a x hx; omega

theorem shaped_sound {n : Netlist} {lo top : Nat} (h : shaped n lo top = true) : Shape n lo top := by
  simp only [shaped, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, (distinct_nodup h.1.2).2, h.2⟩

section View
variable {n : Netlist} {lo top : Nat} (sh : Shape n lo top) (s u : Env)
include sh

theorem view_low {w i : Nat} (h : i < lo) : view n s u w i = ports n s u w i := by
  rw [view, run_frame _ sh.outputs _ _ _ (Nat.lt_of_lt_of_le h sh.first), run_frame _ sh.gates _ _ _ h]

/-- A register shows the state. -/
theorem view_register {r : Binding} (m : r ∈ n.next) : view n s u r.width r.id = s r.width r.id := by
  rw [view_low sh s u (sh.registers r m).1, ports, loaded, ite_eq_left ⟨r, m, rfl⟩]

/-- A number below the gates that is no register shows the input. -/
theorem view_input {w i : Nat} (h : i < lo) (no : ∀ r ∈ n.next, r.id ≠ i) : view n s u w i = u w i := by
  rw [view_low sh s u h, ports, loaded, ite_eq_right]
  rintro ⟨r, m, e⟩
  exact no r m (congrArg Prod.snd e)

theorem view_gate {g : Binding} (m : g ∈ n.gates) : view n s u g.width g.id = g.rhs.eval (view n s u) := by
  have fixed := run_fixed _ sh.gates (ports n s u) g m
  have same : ∀ w i, i < top → view n s u w i = run n.gates (ports n s u) w i :=
    fun w i h => run_frame _ sh.outputs _ _ _ h
  rw [same _ _ (sh.below g m), fixed]
  have low : ∀ (gs : List Binding) (l : Nat), ordered l gs = true → ∀ g ∈ gs, under g.id g.rhs = true := by
    intro gs
    induction gs with
    | nil => intro _ _ g h; cases h
    | cons x xs ih =>
      intro l ok g hg
      simp only [ordered, Bool.and_eq_true] at ok
      rcases List.mem_cons.mp hg with e | e
      · subst e; exact ok.1.2
      · exact ih _ ok.2 g e
  exact (eval_under _ (low _ _ sh.gates g m) fun w i h => same w i (Nat.lt_trans h (sh.below g m))).symm

theorem view_output {o : Binding} (m : o ∈ n.outputs) :
    view n s u o.width o.id = o.rhs.eval (view n s u) := run_fixed _ sh.outputs _ o m

omit sh in
theorem results_mem {rows : List Binding} (distinct : (rows.map (·.id)).Nodup) (wires : Env)
    {b : Binding} (m : b ∈ rows) : results rows wires b.width b.id = b.rhs.eval wires := by
  have key : ∀ (rows : List Binding) (env : Env), (rows.map (·.id)).Nodup →
      (∀ w i, (∀ r ∈ rows, r.id ≠ i) →
        install (rows.map Binding.source) env (fun _ b => b.read wires) w i = env w i) ∧
      (∀ b ∈ rows, install (rows.map Binding.source) env (fun _ b => b.read wires) b.width b.id = b.rhs.eval wires) := by
    intro rows
    induction rows with
    | nil => intro env _; exact ⟨fun _ _ _ => rfl, fun _ h => by cases h⟩
    | cons r rs ih =>
      intro env nd
      rw [List.map_cons, List.nodup_cons] at nd
      obtain ⟨keep, hit⟩ := ih (write env r.width r.id (r.rhs.eval wires).toNat) nd.2
      constructor
      · intro w i no
        refine (keep w i fun x hx => no x (List.mem_cons_of_mem _ hx)).trans ?_
        unfold write; rw [ite_eq_right]
        intro e; exact no r (List.mem_cons_self ..) (congrArg Prod.snd e)
      · intro b hb
        rcases List.mem_cons.mp hb with e | e
        · subst e
          refine (keep _ _ fun x hx e => nd.1 (List.mem_map.mpr ⟨x, hx, e⟩)).trans ?_
          simp [write]
        · exact hit b e
  exact (key rows zeros distinct).2 b m

/-- An output shows the observed value. -/
theorem view_observe {o : Binding} (m : o ∈ n.outputs) :
    view n s u o.width o.id = n.compiledObserve s u o.width o.id := by
  rw [Netlist.observe_correct, Sweep.observe_eq, results_mem (ordered_nodup sh.outputs).2 _ m]
  rw [view_output sh s u m]
  apply eval_reads
  intro p hp
  rcases sh.apart o m p hp with h | h
  · exact run_frame _ sh.outputs _ _ _ h
  · have keep : ∀ (bs : List Binding) (env : Env), (∀ x ∈ bs, x.id ≠ p.2) →
        run bs env p.1 p.2 = env p.1 p.2 := by
      intro bs
      induction bs with
      | nil => intro _ _; rfl
      | cons x xs ih =>
        intro env no
        rw [Sweep.run_cons, ih _ fun y hy => no y (List.mem_cons_of_mem _ hy)]
        unfold write; rw [ite_eq_right]
        intro e; exact no x (List.mem_cons_self ..) (congrArg Prod.snd e)
    exact keep _ _ h

/-- The next sample shows the register's next value. -/
theorem view_next {r : Binding} (m : r ∈ n.next) (u' : Env) :
    view n (n.compiledStep s u) u' r.width r.id = r.rhs.eval (view n s u) := by
  rw [view_register sh _ _ m, Netlist.step_correct, Sweep.step_eq, results_mem sh.unique _ m]
  apply eval_under _ (sh.registers r m).2
  intro w i h
  exact (run_frame _ sh.outputs _ _ _ h).symm

end View
/-! ## A window of cycles -/

/-- All samples of a window of k cycles. Wire i of sample f has number `k*i + f`. -/
def window (k : Nat) (v : Nat → Env) : Env := fun w j => v (j % k) w (j / k)

theorem window_at {k f : Nat} (h : f < k) (v : Nat → Env) (w i : Nat) :
    window k v w (k*i + f) = v f w i := by
  have a : (k*i + f) % k = f := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h]
  have b : (k*i + f) / k = i := by
    rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
  rw [window, a, b]

/-- A one-bit condition on one sample, or on the whole window. -/
inductive Fact where
  | at (frame : Nat) (e : Expr 1)
  | over (e : Expr 1)

def Fact.Holds (k : Nat) (v : Nat → Env) : Fact → Prop
  | .at f e => e.eval (v f) = 1
  | .over e => e.eval (window k v) = 1

instance (k : Nat) (v : Nat → Env) (p : Fact) : Decidable (p.Holds k v) := by
  cases p <;> unfold Fact.Holds <;> infer_instance

inductive Job where
  /-- Wire without a definition. -/
  | free (width frame id : Nat)
  /-- Wire `id` of sample `to` has the value of an expression over sample `src`. -/
  | wire (width to id src : Nat) (rhs : Expr width)
  | given (p : Fact)
  | goal (p : Fact)

/-- Continue with a table whose root is computed. -/
noncomputable def hold (t : Table) (k : Table → Bool) : Bool :=
  @Trie.rec _ (fun _ => Bool) (k .empty) (fun v l r _ _ => k (.node v l r)) t

theorem hold_eq (t : Table) (k : Table → Bool) : hold t k = k t := by cases t <;> rfl

/-- Literals of the wires of sample f. -/
noncomputable def lookup (k f : Nat) (t : Table) : Lookup := fun i => t.find (Nat.add (Nat.mul k i) f)

def Fact.expr : Fact → Expr 1
  | .at _ e | .over e => e

noncomputable def Fact.blast (k : Nat) (t : Table) (p : Fact) : Nat → List Clause → Result → Bool :=
  @Fact.rec (fun _ => Nat → List Clause → Result → Bool)
    (fun f e o acc r => test (Nat.ble (Nat.succ f) k) (Blast.blast (lookup k f t) e o acc r) false)
    (fun e => Blast.blast (fun i => t.find i) e) p

abbrev State := Nat → Table → List Nat → List Clause → (List Clause → Bool) → Bool

/-- Collect the clauses of all jobs. The last clause says that some goal fails. The
result is false if an expression reads a wire that the table lacks. -/
noncomputable def emit (k : Nat) (js : List Job) : State :=
  @List.rec Job (fun _ => State) (fun _ _ goals acc done => done (.any goals :: acc))
    (fun j _ ih => @Job.rec (fun _ => State)
      (fun w f i o t goals acc done => test (Nat.ble (Nat.succ f) k)
        (hold (t.store (Nat.add (Nat.mul k i) f) (w, fresh w o)) fun t =>
          force (Nat.add o w) fun o => ih o t goals acc done) false)
      (fun w f i src e o t goals acc done => test (Nat.ble (Nat.succ f) k) (test (Nat.ble (Nat.succ src) k)
        (Blast.blast (lookup k src t) e o acc fun r o acc =>
          hold (t.store (Nat.add (Nat.mul k i) f) (w, r)) fun t => ih o t goals acc done) false) false)
      (fun p o t goals acc done => p.blast k t o acc fun r o acc =>
        ih o t goals (.one (last r) :: acc) done)
      (fun p o t goals acc done => p.blast k t o acc fun r o acc =>
        ih o t (Nat.xor (last r) 1 :: goals) acc done) j) js

/-- What a job says about the samples of the window. -/
def Job.Truthful (k : Nat) (v : Nat → Env) : Job → Prop
  | .free .. => True
  | .wire w f i src e => v f w i = e.eval (v src)
  | .given p => p.Holds k v
  | .goal _ => True

def Fact.env (k : Nat) (v : Nat → Env) : Fact → Env
  | .at f _ => v f
  | .over _ => window k v

theorem Fact.holds_iff (k : Nat) (v : Nat → Env) (p : Fact) :
    p.Holds k v ↔ p.expr.eval (p.env k v) = 1 := by cases p <;> rfl

/-- Values of the internal variables, by position. -/
noncomputable def assign (k : Nat) (v : Nat → Env) : List Job → Nat → Nat → Bool
  | [], _, _ => false
  | .free w f i :: js, b, x =>
    if x < b + w then (v f w i).getLsbD (x - b) else assign k v js (b + w) x
  | .wire w _ _ src e :: js, b, x =>
    if x < b + size e then mean (v src) w e (x - b) else assign k v js (b + size e) x
  | .given p :: js, b, x | .goal p :: js, b, x =>
    if x < b + size p.expr then mean (p.env k v) 1 p.expr (x - b) else assign k v js (b + size p.expr) x

theorem lookup_fits {k f : Nat} (h : f < k) {val : Valuation} {t : Table} {v : Nat → Env}
    (fits : Fits val t.get (window k v)) : Fits val (lookup k f t) (v f) := by
  intro i w l found
  rw [lookup, Trie.find_eq] at found
  have := fits _ _ _ found
  change Rep val (window k v w (k*i + f)) l at this
  rwa [window_at h] at this

theorem store_fits {k f : Nat} (h : f < k) {val : Valuation} {t : Table} {v : Nat → Env} {w i : Nat} {l : Bits}
    (fits : Fits val t.get (window k v)) (r : Rep val (v f w i) l) :
    Fits val (t.store (Nat.add (Nat.mul k i) f) (w, l)).get (window k v) := by
  intro j m l' found
  rw [Trie.store_eq, Trie.get_put] at found
  split at found
  · next e =>
    cases found; rw [← e]
    change Rep val (window k v w (k*i + f)) l
    rw [window_at h]; exact r
  · exact fits j m l' found

theorem fact_blast {k : Nat} {val : Valuation} (zero : val 32 = false) {t : Table} {v : Nat → Env}
    (fits : Fits val t.get (window k v)) (p : Fact) {o : Nat} {acc : List Clause} {r : Result}
    (h : p.blast k t o acc r = true) (big : 32 ≤ o)
    (own : ∀ i, i < size p.expr → val (o + i) = mean (p.env k v) 1 p.expr i) :
    ∃ l acc', r l (o + size p.expr) acc' = true ∧ Is val (last l) (decide (p.Holds k v)) ∧ (Sat val acc → Sat val acc') := by
  have one : ∀ x : BitVec 1, x.msb = decide (x = 1) := by decide
  cases p with
  | «at» f e =>
    change test _ _ _ = true at h
    rw [test_eq] at h
    split at h
    · next low =>
      rw [ble_iff] at low
      obtain ⟨l, acc', h, r, s⟩ := blast_sound zero (lookup_fits low fits) e o acc _ h big own
      refine ⟨l, acc', h, ?_, s⟩
      have := last_rep zero r
      rw [one] at this; exact this
    · cases h
  | over e =>
    have fits' : Fits val (fun i => t.find i) (window k v) := by
      intro i w l found
      dsimp only at found
      rw [Trie.find_eq] at found; exact fits _ _ _ found
    obtain ⟨l, acc', h, r, s⟩ := blast_sound zero fits' e o acc _ h big own
    refine ⟨l, acc', h, ?_, s⟩
    have := last_rep zero r
    rw [one] at this; exact this

/-- If all jobs tell the truth and some goal fails, all clauses hold. -/
theorem emit_sound {k : Nat} {v : Nat → Env} {val : Valuation} (zero : val 32 = false) (js : List Job)
    (o : Nat) (t : Table) (goals : List Nat) (acc : List Clause) (done : List Clause → Bool)
    (h : emit k js o t goals acc done = true) (big : 32 ≤ o)
    (agree : ∀ x, o ≤ x → val x = assign k v js o x) (fits : Fits val t.get (window k v))
    (true_ : ∀ j ∈ js, j.Truthful k v) :
    ∃ cs, done cs = true ∧
      ((Clause.Holds val (.any goals) ∨ ∃ p, Job.goal p ∈ js ∧ ¬ p.Holds k v) → Sat val acc → Sat val cs) := by
  induction js generalizing o t goals acc with
  | nil =>
    refine ⟨_, h, fun fails s => ?_⟩
    rcases fails with f | ⟨p, m, _⟩
    · exact s.cons f
    · cases m
  | cons j js ih =>
    have tail : ∀ j ∈ js, j.Truthful k v := fun j h => true_ j (List.mem_cons_of_mem _ h)
    have head := true_ j (List.mem_cons_self ..)
    have later : ∀ {j : Job} {G : Prop}, (∀ p, j ≠ Job.goal p) → (G ∨ ∃ p, Job.goal p ∈ j :: js ∧ ¬ p.Holds k v) →
        (G ∨ ∃ p, Job.goal p ∈ js ∧ ¬ p.Holds k v) := by
      intro j G no f
      rcases f with f | ⟨p, m, bad⟩
      · exact .inl f
      · rcases List.mem_cons.mp m with e | e
        · exact absurd e.symm (no p)
        · exact .inr ⟨p, e, bad⟩
    cases j with
    | free w f i =>
      change test _ (hold _ fun t => force _ fun o => emit k js o t goals acc done) _ = true at h
      rw [test_eq] at h
      split at h
      · next low =>
        rw [ble_iff] at low
        rw [hold_eq, force_eq] at h
        obtain ⟨n, l⟩ := fresh_lits (v := val) w o big
        obtain ⟨cs, d, s⟩ := ih (o+w) _ _ _ h (by omega)
          (fun x hx => by rw [agree x (by omega), assign, ite_eq_right (by omega)])
          (store_fits low fits ⟨n, l.congr fun j hj => by
            rw [agree _ (by omega), assign, ite_eq_left (by omega)]; congr 1; omega⟩) tail
        exact ⟨cs, d, fun f => s (later (by intro p e; cases e) f)⟩
      · cases h
    | wire w f i src e =>
      change test _ (test _ (Blast.blast _ e o acc fun r o acc => hold _ fun t => emit k js o t goals acc done) _) _ = true at h
      simp only [test_eq] at h
      split at h
      · next low =>
        split at h
        · next low' =>
          rw [ble_iff] at low low'
          obtain ⟨l, acc', h, r, s₁⟩ := blast_sound zero (lookup_fits low' fits) e o acc _ h big (fun i hi => by
            rw [agree _ (by omega), assign, ite_eq_left (by omega)]; congr 1; omega)
          rw [hold_eq] at h
          have same : v f w i = e.eval (v src) := head
          obtain ⟨cs, d, s⟩ := ih _ _ _ _ h (by omega)
            (fun x hx => by rw [agree x (by omega), assign, ite_eq_right (by omega)])
            (store_fits low fits (by rw [same]; exact r)) tail
          exact ⟨cs, d, fun f a => s (later (by intro p e; cases e) f) (s₁ a)⟩
        · cases h
      · cases h
    | given p =>
      change p.blast k t o acc (fun r o acc => emit k js o t goals (.one (last r) :: acc) done) = true at h
      obtain ⟨l, acc', h, i, s₁⟩ := fact_blast zero fits p h big (fun i hi => by
        rw [agree _ (by omega), assign, ite_eq_left (by omega)]; congr 1; omega)
      obtain ⟨cs, d, s⟩ := ih _ _ _ _ h (by omega)
        (fun x hx => by rw [agree x (by omega), assign, ite_eq_right (by omega)]) fits tail
      exact ⟨cs, d, fun f a => s (later (by intro p e; cases e) f) ((s₁ a).cons (by
        have yes : p.Holds k v := head
        rw [decide_eq_true yes] at i; exact i))⟩
    | goal p =>
      change p.blast k t o acc (fun r o acc => emit k js o t (Nat.xor (last r) 1 :: goals) acc done) = true at h
      obtain ⟨l, acc', h, i, s₁⟩ := fact_blast zero fits p h big (fun i hi => by
        rw [agree _ (by omega), assign, ite_eq_left (by omega)]; congr 1; omega)
      obtain ⟨cs, d, s⟩ := ih _ _ _ _ h (by omega)
        (fun x hx => by rw [agree x (by omega), assign, ite_eq_right (by omega)]) fits tail
      refine ⟨cs, d, fun f a => s ?_ (s₁ a)⟩
      rcases f with ⟨l, m, y⟩ | ⟨q, m, bad⟩
      · exact .inl ⟨l, List.mem_cons_of_mem _ m, y⟩
      · rcases List.mem_cons.mp m with e | e
        · cases e
          have i := i.flip
          rw [decide_eq_false bad] at i
          exact .inl ⟨_, List.mem_cons_self .., i⟩
        · exact .inr ⟨q, e, bad⟩

/-- A refuted job list proves its goals from its premises. -/
theorem emit_refuted {k : Nat} {js : List Job} {p : Steps}
    (ok : emit k js 33 .empty [] [] (fun cs => refutes cs p) = true)
    {v : Nat → Env} (true_ : ∀ j ∈ js, j.Truthful k v) : ∀ q, Job.goal q ∈ js → q.Holds k v := by
  intro q hq
  apply Classical.byContradiction
  intro bad
  have zero : (fun x => if x = 32 then false else assign k v js 33 x) 32 = false := rfl
  obtain ⟨cs, d, s⟩ := emit_sound (val := fun x => if x = 32 then false else assign k v js 33 x) zero js 33 .empty [] [] _ ok
    (by omega) (fun x h => ite_eq_right (by omega)) (by intro i w l h; simp at h) true_
  exact refutes_sound d zero (s (.inr ⟨q, hq, bad⟩) (by intro c h; cases h))

/-! ## Claims about a circuit -/

/-- The bindings with the listed numbers. Both lists are in increasing order. -/
noncomputable def chosen (bs : List Binding) : List Nat → List Binding :=
  @List.rec Binding (fun _ => List Nat → List Binding) (fun _ => [])
    (fun b _ ih is => @List.rec Nat (fun _ => List Binding) []
      (fun i rest _ => @Bool.rec (fun _ => List Binding) (ih is) (b :: ih rest) (Nat.beq b.id i)) is) bs

theorem chosen_mem {bs : List Binding} {is : List Nat} : ∀ b ∈ chosen bs is, b ∈ bs := by
  induction bs generalizing is with
  | nil => intro b h; cases h
  | cons x xs ih =>
    cases is with
    | nil => intro b h; cases h
    | cons i is =>
      intro b hb
      change b ∈ @Bool.rec (fun _ => List Binding) (chosen xs (i :: is)) (x :: chosen xs is) (Nat.beq x.id i) at hb
      cases h : Nat.beq x.id i <;> rw [h] at hb
      · exact List.mem_cons_of_mem _ (ih b hb)
      · rcases List.mem_cons.mp hb with e | e
        · subst e; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih b e)

/-- Put the images of a list before another list. -/
noncomputable def onto (f : α → Job) (l : List α) (rest : List Job) : List Job :=
  @List.rec α (fun _ => List Job) rest (fun x _ ih => f x :: ih) l

theorem onto_mem {f : α → Job} {l : List α} {rest : List Job} {j : Job} :
    j ∈ onto f l rest ↔ (∃ x ∈ l, f x = j) ∨ j ∈ rest := by
  induction l with
  | nil => simp [onto]
  | cons x l ih =>
    change j ∈ f x :: onto f l rest ↔ _
    rw [List.mem_cons, ih]
    simp only [List.mem_cons, exists_eq_or_imp, or_assoc]
    constructor <;> rintro (h | h)
    · exact .inl h.symm
    · exact .inr h
    · exact .inl h.symm
    · exact .inr h

/-- The parts of one sample that a proof uses. -/
structure Use where
  free : List (Nat × Nat)
  gates : List Nat
  outputs : List Nat
  /-- Registers whose next values define the following sample. -/
  next : List Nat

/-- Jobs of the samples from f on. The last sample defines no next values. -/
noncomputable def unroll (n : Netlist) (cs : List Use) (rest : List Job) : Nat → List Job :=
  @List.rec Use (fun _ => Nat → List Job) (fun _ => rest) (fun c cs ih f =>
    onto (fun p : Nat × Nat => .free p.1 f p.2) c.free <|
    onto (fun g : Binding => .wire g.width f g.id f g.rhs) (chosen n.gates c.gates) <|
    onto (fun g : Binding => .wire g.width f g.id f g.rhs) (chosen n.outputs c.outputs) <|
    @List.rec Use (fun _ => List Job) (ih (Nat.succ f)) (fun _ _ _ =>
      onto (fun g : Binding => .wire g.width (Nat.succ f) g.id f g.rhs) (chosen n.next c.next) (ih (Nat.succ f))) cs) cs

/-- Some members of a list: skip g of them, take one, and go on with the next number. -/
noncomputable def pick (ps : List α) : Nat → List Nat → List α :=
  @List.rec α (fun _ => Nat → List Nat → List α) (fun _ _ => [])
    (fun p _ ih g gs => @Nat.rec (fun _ => List α)
      (p :: @List.rec Nat (fun _ => List α) [] (fun g gs _ => ih g gs) gs) (fun g _ => ih g gs) g) ps

theorem pick_mem {ps : List α} {g : Nat} {gs : List Nat} : ∀ q ∈ pick ps g gs, q ∈ ps := by
  induction ps generalizing g gs with
  | nil => intro q h; cases h
  | cons p ps ih =>
    intro q h
    cases g with
    | succ g => exact List.mem_cons_of_mem _ (ih q h)
    | zero =>
      rcases List.mem_cons.mp h with e | h
      · subst e; exact List.mem_cons_self ..
      · cases gs with
        | nil => cases h
        | cons g gs => exact List.mem_cons_of_mem _ (ih q h)

noncomputable def picked (ps : List α) (gs : List Nat) : List α :=
  @List.rec Nat (fun _ => List α) [] (fun g gs _ => pick ps g gs) gs

theorem picked_mem {ps : List α} {gs : List Nat} : ∀ q ∈ picked ps gs, q ∈ ps := by
  cases gs with
  | nil => intro q h; cases h
  | cons g gs => exact pick_mem

structure Proof where
  uses : List Use
  /-- The premises that the proof needs, each by the number of premises skipped before it. -/
  needs : List Nat
  steps : Steps

noncomputable def jobs (n : Netlist) (uses : List Use) (pre post : List Fact) : List Job :=
  unroll n uses (onto .given pre (onto .goal post [])) 0

/-- The premises imply the goals in every window of consecutive samples. -/
noncomputable def check (n : Netlist) (p : Proof) (pre post : List Fact) : Bool :=
  emit p.uses.length (jobs n p.uses (picked pre p.needs) post) 33 .empty [] [] fun cs => refutes cs p.steps

theorem unroll_true {n : Netlist} {lo top : Nat} (sh : Shape n lo top) (k : Nat) {v : Nat → Env}
    (s : Nat → Env) (u : Nat → Env) (shows : ∀ f, v f = view n (s f) (u f))
    (moves : ∀ f, s (f+1) = n.compiledStep (s f) (u f)) (cs : List Use) (rest : List Job) (f : Nat)
    (h : ∀ j ∈ rest, j.Truthful k v) : ∀ j ∈ unroll n cs rest f, j.Truthful k v := by
  induction cs generalizing f with
  | nil => exact h
  | cons c cs ih =>
    intro j hj
    rcases onto_mem.mp hj with ⟨p, _, e⟩ | hj
    · subst e; trivial
    rcases onto_mem.mp hj with ⟨g, m, e⟩ | hj
    · subst e; simp only [Job.Truthful, shows]; exact view_gate sh _ _ (chosen_mem g m)
    rcases onto_mem.mp hj with ⟨g, m, e⟩ | hj
    · subst e; simp only [Job.Truthful, shows]; exact view_output sh _ _ (chosen_mem g m)
    cases cs with
    | nil => exact ih (f+1) j hj
    | cons c' cs =>
      rcases onto_mem.mp hj with ⟨g, m, e⟩ | hj
      · subst e
        simp only [Job.Truthful, shows]
        change view n (s (f+1)) _ _ _ = _
        rw [moves]; exact view_next sh _ _ (chosen_mem g m) _
      · exact ih (f+1) j hj

theorem unroll_mem {n : Netlist} {cs : List Use} {rest : List Job} {f : Nat} {j : Job} (h : j ∈ rest) :
    j ∈ unroll n cs rest f := by
  induction cs generalizing f with
  | nil => exact h
  | cons c cs ih =>
    refine onto_mem.mpr (.inr (onto_mem.mpr (.inr (onto_mem.mpr (.inr ?_)))))
    cases cs with
    | nil => exact ih (f := f+1)
    | cons c' cs => exact onto_mem.mpr (.inr ih)

/-- The samples of a window that starts at cycle t. -/
def from_ (n : Netlist) (s : Env) (u : Nat → Env) (t : Nat) : Nat → Env := fun f => trace n s u (t+f)

theorem check_sound {n : Netlist} {lo top : Nat} (sh : shaped n lo top = true) {p : Proof}
    {pre post : List Fact} (ok : check n p pre post = true) (s : Env) (u : Nat → Env) (t : Nat)
    (given_ : ∀ q ∈ pre, q.Holds p.uses.length (from_ n s u t)) :
    ∀ q ∈ post, q.Holds p.uses.length (from_ n s u t) := by
  intro q hq
  refine emit_refuted ok (v := from_ n s u t) ?_ q (unroll_mem (onto_mem.mpr (.inr (onto_mem.mpr (.inl ⟨q, hq, rfl⟩)))))
  apply unroll_true (shaped_sound sh) _ (fun f => n.compiledStateAt s u (t+f)) (fun f => u (t+f))
    (fun _ => rfl) (fun _ => rfl)
  intro j hj
  rcases onto_mem.mp hj with ⟨p, m, e⟩ | hj
  · subst e; exact given_ p (picked_mem p m)
  rcases onto_mem.mp hj with ⟨p, _, e⟩ | hj
  · subst e; trivial
  · cases hj

/-! ## Induction over time -/

/-- Every condition at every listed sample of the window. -/
def spread (frames : List Nat) (es : List (Expr 1)) : List Fact :=
  frames.flatMap fun f => es.map (.at f)

theorem spread_holds {k : Nat} {v : Nat → Env} {fs : List Nat} {es : List (Expr 1)} :
    (∀ q ∈ spread fs es, q.Holds k v) ↔ ∀ f ∈ fs, ∀ e ∈ es, e.eval (v f) = 1 := by
  constructor
  · intro h f hf e he
    exact h (.at f e) (List.mem_flatMap.mpr ⟨f, hf, List.mem_map_of_mem he⟩)
  · intro h q hq
    obtain ⟨f, hf, m⟩ := List.mem_flatMap.mp hq
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp m
    exact h f hf e he

/-- A circuit, the conditions assumed at every cycle, those of the first `hold` cycles, usually
a reset, and the invariant. The invariant is claimed from cycle `first` on. -/
structure Claim where
  always : List (Expr 1)
  start : List (Expr 1)
  hold : Nat
  first : Nat
  invariant : List (Expr 1)

/-- The surroundings respect the assumptions. -/
def Claim.Assumed (c : Claim) (n : Netlist) (s : Env) (u : Nat → Env) : Prop :=
  (∀ t, t < c.hold → ∀ e ∈ c.start, e.eval (trace n s u t) = 1) ∧ ∀ t, ∀ e ∈ c.always, e.eval (trace n s u t) = 1

/-- The listed conditions hold at the first d cycles that the invariant is claimed for. -/
noncomputable def Claim.base (c : Claim) (n : Netlist) (d : Nat) (p : Proof) (post : List (Expr 1)) : Bool :=
  p.uses.length == c.first + d &&
  check n p (spread (List.range c.hold) c.start ++ spread (List.range (c.first + d)) c.always)
    (spread ((List.range d).map (c.first + ·)) post)

/-- The meaning of a checked beginning. -/
def Claim.Begun (c : Claim) (n : Netlist) (d : Nat) (post : List (Expr 1)) : Prop :=
  ∀ (s : Env) (u : Nat → Env), c.Assumed n s u → ∀ j, j < d → ∀ e ∈ post, e.eval (trace n s u (c.first + j)) = 1

theorem Claim.begun {c : Claim} {n : Netlist} {lo top d : Nat} {p : Proof} {post : List (Expr 1)}
    (sh : shaped n lo top = true) (base : c.base n d p post = true) : c.Begun n d post := by
  intro s u h j hj
  simp only [Claim.base, Bool.and_eq_true] at base
  have r := check_sound sh base.2 s u 0 (by
    intro q hq
    rcases List.mem_append.mp hq with m | m
    · refine spread_holds.mpr ?_ q m
      intro f hf e he
      rw [from_, Nat.zero_add]; exact h.1 f (List.mem_range.mp hf) e he
    · refine spread_holds.mpr ?_ q m
      intro f _ e he; exact h.2 _ e he)
  have r := spread_holds.mp r (c.first + j) (List.mem_map_of_mem (List.mem_range.mpr hj))
  intro e he
  have := r e he
  rwa [from_, Nat.zero_add] at this

/-- Beginnings for parts of the invariant give the beginning for all of it. -/
theorem Claim.Begun.append {c : Claim} {n : Netlist} {d : Nat} {a b : List (Expr 1)} (ha : c.Begun n d a)
    (hb : c.Begun n d b) : c.Begun n d (a ++ b) := by
  intro s u h j hj e he
  rcases List.mem_append.mp he with m | m
  · exact ha s u h j hj e m
  · exact hb s u h j hj e m

/-- If the invariant holds in d successive cycles, the listed conditions hold in the next. -/
noncomputable def Claim.step (c : Claim) (n : Netlist) (d : Nat) (p : Proof) (post : List (Expr 1)) : Bool :=
  p.uses.length == d + 1 &&
  check n p (spread (List.range (d+1)) c.always ++ spread (List.range d) c.invariant) (spread [d] post)

/-- The meaning of a checked step, for every execution and time. -/
def Claim.Kept (c : Claim) (n : Netlist) (d : Nat) (post : List (Expr 1)) : Prop :=
  ∀ (s : Env) (u : Nat → Env) (t : Nat), (∀ f, ∀ e ∈ c.always, e.eval (trace n s u f) = 1) →
    (∀ f, f < d → ∀ e ∈ c.invariant, e.eval (trace n s u (t+f)) = 1) →
    ∀ e ∈ post, e.eval (trace n s u (t+d)) = 1

theorem Claim.kept {c : Claim} {n : Netlist} {lo top d : Nat} {p : Proof} {post : List (Expr 1)}
    (sh : shaped n lo top = true) (step : c.step n d p post = true) : c.Kept n d post := by
  intro s u t assumed before e he
  simp only [Claim.step, Bool.and_eq_true] at step
  have r := check_sound sh step.2 s u t (by
    intro q hq
    rcases List.mem_append.mp hq with m | m
    · exact spread_holds.mpr (fun f _ e he => assumed _ e he) q m
    · exact spread_holds.mpr (fun f hf e he => before f (List.mem_range.mp hf) e he) q m)
  exact spread_holds.mp r d (List.mem_singleton.mpr rfl) e he

/-- Steps for parts of the invariant give the step for all of it. -/
theorem Claim.Kept.append {c : Claim} {n : Netlist} {d : Nat} {a b : List (Expr 1)} (ha : c.Kept n d a)
    (hb : c.Kept n d b) : c.Kept n d (a ++ b) := by
  intro s u t x y e he
  rcases List.mem_append.mp he with m | m
  · exact ha s u t x y e m
  · exact hb s u t x y e m

/-- The same claim with more conditions in its invariant. -/
def Claim.more (c : Claim) (rest : List (Expr 1)) : Claim := { c with invariant := c.invariant ++ rest }

/-- What begins with a claim also begins with a larger one. -/
theorem Claim.Begun.more {c : Claim} {n : Netlist} {d : Nat} {post : List (Expr 1)} (rest : List (Expr 1))
    (h : c.Begun n d post) : (c.more rest).Begun n d post := h

/-- A larger invariant keeps what a smaller one keeps. -/
theorem Claim.Kept.more {c : Claim} {n : Netlist} {d : Nat} {post : List (Expr 1)} (rest : List (Expr 1))
    (h : c.Kept n d post) : (c.more rest).Kept n d post :=
  fun s u t x y => h s u t x fun f hf e he => y f hf e (List.mem_append_left _ he)

theorem Claim.holds {c : Claim} {n : Netlist} {d : Nat} (base : c.Begun n d c.invariant) (step : c.Kept n d c.invariant)
    (s : Env) (u : Nat → Env) (h : c.Assumed n s u) (t : Nat) (late : c.first ≤ t) :
    ∀ e ∈ c.invariant, e.eval (trace n s u t) = 1 := by
  have early := base s u h
  have all : ∀ j, ∀ e ∈ c.invariant, e.eval (trace n s u (c.first + j)) = 1 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases small : j < d
      · exact early j small
      · intro e he
        have := step s u (c.first + (j - d)) h.2 (fun f hf e he => by
          have := ih (j - d + f) (by omega) e he
          rwa [← Nat.add_assoc] at this) e he
        have eq : c.first + (j - d) + d = c.first + j := by omega
        rwa [eq] at this
  have := all (t - c.first)
  have eq : c.first + (t - c.first) = t := by omega
  rwa [eq] at this

/-- Facts about a window that follow from the invariant at each of its samples. -/
noncomputable def Claim.gives (c : Claim) (n : Netlist) (p : Proof) (post : List Fact) : Bool :=
  check n p (spread (List.range p.uses.length) (c.always ++ c.invariant)) post

theorem Claim.follows {c : Claim} {n : Netlist} {lo top d : Nat} {r : Proof} {post : List Fact}
    (sh : shaped n lo top = true) (base : c.Begun n d c.invariant) (step : c.Kept n d c.invariant)
    (gives : c.gives n r post = true) (s : Env) (u : Nat → Env) (h : c.Assumed n s u) (t : Nat)
    (late : c.first ≤ t) : ∀ f ∈ post, f.Holds r.uses.length (from_ n s u t) := by
  refine check_sound sh gives s u t (spread_holds.mpr ?_)
  intro f _ e he
  rcases List.mem_append.mp he with m | m
  · exact h.2 _ e m
  · exact Claim.holds base step s u h (t+f) (by omega) e m

/-- One listed condition at every cycle from the first on. -/
theorem Claim.fact {c : Claim} {n : Netlist} {d : Nat} (k : Nat) {e : Expr 1}
    (at_ : c.invariant[k]? = some e) (base : c.Begun n d c.invariant)
    (step : c.Kept n d c.invariant) (s : Env) (u : Nat → Env) (h : c.Assumed n s u) (t : Nat)
    (late : c.first ≤ t) : e.eval (trace n s u t) = 1 :=
  Claim.holds base step s u h t late e (List.mem_of_getElem? at_)

/-- One listed fact about every window from the first cycle on. -/
theorem Claim.link {c : Claim} {n : Netlist} {lo top d : Nat} {r : Proof} {post : List Fact} (k : Nat)
    {f : Fact} (at_ : post[k]? = some f) (sh : shaped n lo top = true) (base : c.Begun n d c.invariant)
    (step : c.Kept n d c.invariant) (gives : c.gives n r post = true) (s : Env) (u : Nat → Env)
    (h : c.Assumed n s u) (t : Nat) (late : c.first ≤ t) : f.Holds r.uses.length (from_ n s u t) :=
  Claim.follows sh base step gives s u h t late f (List.mem_of_getElem? at_)

/-- Without an invariant, facts about a window need only the assumptions. -/
theorem Claim.free {c : Claim} {n : Netlist} {lo top : Nat} {r : Proof} {post : List Fact} (k : Nat)
    {f : Fact} (at_ : post[k]? = some f) (sh : shaped n lo top = true) (none_ : c.invariant = [])
    (gives : c.gives n r post = true) (s : Env) (u : Nat → Env) (h : c.Assumed n s u) (t : Nat) :
    f.Holds r.uses.length (from_ n s u t) := by
  refine check_sound sh gives s u t (spread_holds.mpr ?_) f (List.mem_of_getElem? at_)
  intro f _ e he
  rw [none_, List.append_nil] at he
  exact h.2 _ e he

/-- The same for all listed facts at once. -/
theorem Claim.frees {c : Claim} {n : Netlist} {lo top : Nat} {r : Proof} {post : List Fact}
    (sh : shaped n lo top = true) (none_ : c.invariant = []) (gives : c.gives n r post = true) (s : Env)
    (u : Nat → Env) (h : c.Assumed n s u) (t : Nat) : ∀ f ∈ post, f.Holds r.uses.length (from_ n s u t) := by
  refine check_sound sh gives s u t (spread_holds.mpr ?_)
  intro f _ e he
  rw [none_, List.append_nil] at he
  exact h.2 _ e he

/-- What holds one cycle after a sample with some property, usually an active reset. -/
theorem after {n : Netlist} {lo top : Nat} {p : Proof} {pre post : List (Expr 1)} (sh : shaped n lo top = true)
    (ok : check n p (pre.map (.at 0)) (post.map (.at 1)) = true) (s : Env) (u : Nat → Env) (t : Nat)
    (h : ∀ e ∈ pre, e.eval (trace n s u t) = 1) : ∀ e ∈ post, e.eval (trace n s u (t+1)) = 1 := by
  intro e he
  refine check_sound sh ok s u t ?_ (.at 1 e) (List.mem_map_of_mem he)
  intro q hq
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
  exact h e he

end Verilog2Lean.Induct
