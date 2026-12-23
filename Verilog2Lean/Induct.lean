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

def rising : Nat → List Binding → Bool
  | _, [] => true
  | m, r :: rs => decide (m ≤ r.id) && rising (r.id + 1) rs

def shaped (n : Netlist) (lo top : Nat) : Bool :=
  ordered lo n.gates && ordered top n.outputs && n.gates.all (fun g => decide (g.id < top)) &&
  n.next.all (fun r => decide (r.id < lo) && under top r.rhs) && decide (lo ≤ top) && rising 0 n.next &&
  n.outputs.all (fun o => (reads o.rhs).all fun p => decide (p.2 < top) || n.outputs.all (fun x => x.id != p.2))

theorem rising_nodup {m : Nat} {rs : List Binding} (h : rising m rs = true) :
    (∀ r ∈ rs, m ≤ r.id) ∧ (rs.map (·.id)).Nodup := by
  induction rs generalizing m with
  | nil => simp
  | cons r rs ih =>
    simp only [rising, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨a, b⟩ := ih h.2
    constructor
    · intro x hx
      rcases List.mem_cons.mp hx with e | e
      · subst e; exact h.1
      · have := a x e; omega
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, b⟩
      intro inside
      obtain ⟨x, hx, e⟩ := List.mem_map.mp inside
      have := a x hx; omega

theorem shaped_sound {n : Netlist} {lo top : Nat} (h : shaped n lo top = true) : Shape n lo top := by
  simp only [shaped, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne] at h
  exact ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, (rising_nodup h.1.2).2, h.2⟩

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
  have below : ∀ (bs : List Binding) (l : Nat), ordered l bs = true → rising l bs = true := by
    intro bs
    induction bs with
    | nil => intro _ _; rfl
    | cons x xs ih =>
      intro l ok
      simp only [ordered, Bool.and_eq_true] at ok
      simp only [rising, Bool.and_eq_true]
      exact ⟨ok.1.1, ih _ ok.2⟩
  have distinct := (rising_nodup (below _ _ sh.outputs)).2
  rw [Netlist.observe_correct, Sweep.observe_eq, results_mem distinct _ m]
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

def lookup (k f : Nat) (t : Table) : Lookup := fun i => t.get (k*i + f)

def Fact.lookup (k : Nat) (t : Table) : Fact → Lookup
  | .at f _ => Induct.lookup k f t
  | .over _ => t.get

def Fact.expr : Fact → Expr 1
  | .at _ e | .over e => e

def Fact.ok (k : Nat) (t : Table) (p : Fact) : Bool :=
  (match p with | .at f _ => decide (f < k) | .over _ => true) && ready (p.lookup k t) p.expr

/-- Continue with a number that is already computed. -/
def settled (n : Nat) (f : Nat → α) : α := Nat.rec (f 0) (fun m _ => f (m+1)) n

theorem settled_eq (n : Nat) (f : Nat → α) : settled n f = f n := by cases n <;> rfl

/-- Clauses of all jobs. The last clause says that some goal fails. The flag
is false if an expression reads a wire that the table lacks. -/
def emit (k : Nat) : List Job → Nat → Table → List Nat → Cnf × Bool
  | [], _, _, goals => ([goals], true)
  | .free w f i :: js, b, t, goals =>
    let r := emit k js (b + w) (t.put (k*i + f) (w, (List.range w).map fun j => 2*(b+j))) goals
    (r.1, decide (f < k) && r.2)
  | .wire w f i src e :: js, b, t, goals =>
    let a := blast (lookup k src t) e b
    settled (b + size e) fun next =>
      let r := emit k js next (t.put (k*i + f) (w, a.1)) goals
      (a.2 ++ r.1, decide (f < k) && decide (src < k) && ready (lookup k src t) e && r.2)
  | .given p :: js, b, t, goals =>
    let a := blast (p.lookup k t) p.expr b
    settled (b + size p.expr) fun next =>
      let r := emit k js next t goals
      ([at_ a.1 0] :: (a.2 ++ r.1), p.ok k t && r.2)
  | .goal p :: js, b, t, goals =>
    let a := blast (p.lookup k t) p.expr b
    settled (b + size p.expr) fun next =>
      let r := emit k js next t (flip (at_ a.1 0) :: goals)
      (a.2 ++ r.1, p.ok k t && r.2)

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
def assign (k : Nat) (v : Nat → Env) : List Job → Nat → Nat → Bool
  | [], _, _ => false
  | .free w f i :: js, b, x =>
    if x < b + w then (v f w i).getLsbD (x - b) else assign k v js (b + w) x
  | .wire _ _ _ src e :: js, b, x =>
    if x < b + size e then mean (v src) e (x - b) else assign k v js (b + size e) x
  | .given p :: js, b, x | .goal p :: js, b, x =>
    if x < b + size p.expr then mean (p.env k v) p.expr (x - b) else assign k v js (b + size p.expr) x

theorem lookup_fits {k f : Nat} (h : f < k) {val : Valuation} {t : Table} {v : Nat → Env}
    (fits : Fits val t.get (window k v)) : Fits val (lookup k f t) (v f) := by
  intro i w l found
  have := fits _ _ _ found
  rwa [window_at h] at this

theorem put_fits {k f : Nat} (h : f < k) {val : Valuation} {t : Table} {v : Nat → Env} {w i : Nat} {l : Bits}
    (fits : Fits val t.get (window k v)) (r : Rep val (v f w i) l) :
    Fits val (t.put (k*i + f) (w, l)).get (window k v) := by
  intro j m l' found
  rw [Trie.get_put] at found
  split at found
  · next e => cases found; rw [← e, window_at h]; exact r
  · exact fits j m l' found

theorem fact_blast {k : Nat} {val : Valuation} (zero : val 0 = false) {t : Table} {v : Nat → Env}
    (fits : Fits val t.get (window k v)) (p : Fact) (ok : p.ok k t = true) (b : Nat)
    (own : ∀ i, i < size p.expr → val (b + i) = mean (p.env k v) p.expr i) :
    lit val (at_ (blast (p.lookup k t) p.expr b).1 0) = decide (p.Holds k v) ∧
      Sat val (blast (p.lookup k t) p.expr b).2 := by
  unfold Fact.ok at ok
  rw [Bool.and_eq_true] at ok
  have f : Fits val (p.lookup k t) (p.env k v) := by
    cases p with
    | «at» f e => exact lookup_fits (of_decide_eq_true ok.1) fits
    | over e => exact fits
  obtain ⟨r, s⟩ := blast_sound zero f p.expr b ok.2 own
  refine ⟨?_, s⟩
  rw [r 0]
  have : ∀ x : BitVec 1, x.getLsbD 0 = decide (x = 1) := by decide
  rw [this]; exact decide_eq_decide.mpr (p.holds_iff k v).symm

/-- If all jobs tell the truth and some goal fails, all clauses hold. -/
theorem emit_sound {k : Nat} {v : Nat → Env} {val : Valuation} (zero : val 0 = false) (js : List Job)
    (b : Nat) (t : Table) (goals : List Nat) (ok : (emit k js b t goals).2 = true)
    (agree : ∀ x, b ≤ x → val x = assign k v js b x) (fits : Fits val t.get (window k v))
    (true_ : ∀ j ∈ js, j.Truthful k v)
    (fails : (∃ l ∈ goals, lit val l = true) ∨ ∃ p, Job.goal p ∈ js ∧ ¬ p.Holds k v) :
    Sat val (emit k js b t goals).1 := by
  induction js generalizing b t goals with
  | nil =>
    rcases fails with h | ⟨p, h, _⟩
    · intro c hc
      simp only [emit, List.mem_singleton] at hc
      subst hc; exact h
    · cases h
  | cons j js ih =>
    have tail : ∀ j ∈ js, j.Truthful k v := fun j h => true_ j (List.mem_cons_of_mem _ h)
    have head := true_ j (List.mem_cons_self ..)
    cases j with
    | free w f i =>
      simp only [emit, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
      refine ih _ _ _ ok.2 ?_ (put_fits ok.1 fits ?_) tail ?_
      · intro x hx; rw [agree x (by omega), assign, ite_eq_right (by omega)]
      · refine Rep.map zero fun j hj => ?_
        rw [lit_two_mul, agree _ (by omega), assign, ite_eq_left (by omega)]
        congr 1; omega
      · rcases fails with h | ⟨p, h, no⟩
        · exact .inl h
        · rcases List.mem_cons.mp h with e | e
          · cases e
          · exact .inr ⟨p, e, no⟩
    | wire w f i src e =>
      simp only [emit, settled_eq, Bool.and_eq_true, decide_eq_true_eq] at ok ⊢
      have own : ∀ i, i < size e → val (b + i) = mean (v src) e i := by
        intro i hi
        rw [agree _ (by omega), assign, ite_eq_left (by omega)]
        congr 1; omega
      obtain ⟨r, s⟩ := blast_sound zero (lookup_fits ok.1.1.2 fits) e b ok.1.2 own
      refine s.append (ih _ _ _ ok.2 ?_ (put_fits ok.1.1.1 fits ?_) tail ?_)
      · intro x hx; rw [agree x (by omega), assign, ite_eq_right (by omega)]
      · have h : v f w i = e.eval (v src) := head
        rw [h]; exact r
      · rcases fails with h | ⟨p, h, no⟩
        · exact .inl h
        · rcases List.mem_cons.mp h with e | e
          · cases e
          · exact .inr ⟨p, e, no⟩
    | given p =>
      simp only [emit, settled_eq, Bool.and_eq_true] at ok ⊢
      obtain ⟨r, s⟩ := fact_blast (v := v) zero fits p ok.1 b (by
        intro i hi
        rw [agree _ (by omega), assign, ite_eq_left (by omega)]
        congr 1; omega)
      have rest := ih _ _ _ ok.2 (fun x hx => by
        rw [agree x (by omega), assign, ite_eq_right (by omega)]) fits tail (by
        rcases fails with h | ⟨q, h, no⟩
        · exact .inl h
        · rcases List.mem_cons.mp h with e | e
          · cases e
          · exact .inr ⟨q, e, no⟩)
      intro c hc
      rcases List.mem_cons.mp hc with e | e
      · subst e
        exact ⟨_, List.mem_singleton.mpr rfl, by rw [r]; exact decide_eq_true head⟩
      · exact s.append rest c e
    | goal p =>
      simp only [emit, settled_eq, Bool.and_eq_true] at ok ⊢
      obtain ⟨r, s⟩ := fact_blast (v := v) zero fits p ok.1 b (by
        intro i hi
        rw [agree _ (by omega), assign, ite_eq_left (by omega)]
        congr 1; omega)
      refine s.append (ih _ _ _ ok.2 (fun x hx => by
        rw [agree x (by omega), assign, ite_eq_right (by omega)]) fits tail ?_)
      rcases fails with ⟨l, h, y⟩ | ⟨q, h, no⟩
      · exact .inl ⟨l, List.mem_cons_of_mem _ h, y⟩
      · rcases List.mem_cons.mp h with e | e
        · cases e
          exact .inl ⟨_, List.mem_cons_self .., by rw [lit_flip, r]; simp [no]⟩
        · exact .inr ⟨q, e, no⟩

theorem assign_zero (k : Nat) (v : Nat → Env) (js : List Job) :
    ∃ val : Valuation, val 0 = false ∧ ∀ x, 1 ≤ x → val x = assign k v js 1 x :=
  ⟨fun x => if x = 0 then false else assign k v js 1 x, rfl, fun x h => ite_eq_right (by omega)⟩

/-- A refuted job list proves its goals from its premises. -/
theorem emit_refuted {k : Nat} {js : List Job} {depth : Nat} {steps : List Step}
    (ok : (emit k js 1 .empty []).2 = true) (no : refutes (emit k js 1 .empty []).1 depth steps = true)
    {v : Nat → Env} (true_ : ∀ j ∈ js, j.Truthful k v) : ∀ p, Job.goal p ∈ js → p.Holds k v := by
  intro p hp
  apply Classical.byContradiction
  intro bad
  obtain ⟨val, zero, agree⟩ := assign_zero k v js
  exact refutes_sound no zero (emit_sound zero js 1 .empty [] ok agree
    (by intro i w l h; simp at h) true_ (.inr ⟨p, hp, bad⟩))

/-! ## Claims about a circuit -/

/-- The bindings with the listed numbers. Both lists are in increasing order. -/
def chosen : List Binding → List Nat → List Binding
  | _, [] => []
  | [], _ => []
  | b :: bs, i :: is => if b.id = i then b :: chosen bs is else chosen bs (i :: is)

theorem chosen_mem {bs : List Binding} {is : List Nat} : ∀ b ∈ chosen bs is, b ∈ bs := by
  induction bs generalizing is with
  | nil => cases is <;> simp [chosen]
  | cons x xs ih =>
    cases is with
    | nil => simp [chosen]
    | cons i is =>
      intro b hb
      simp only [chosen] at hb
      split at hb
      · rcases List.mem_cons.mp hb with e | e
        · subst e; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (ih b e)
      · exact List.mem_cons_of_mem _ (ih b hb)

/-- The parts of one sample that a proof uses. -/
structure Use where
  free : List (Nat × Nat)
  gates : List Nat
  outputs : List Nat
  /-- Registers whose next values define the following sample. -/
  next : List Nat

def Use.jobs (n : Netlist) (f : Nat) (c : Use) (last : Bool) : List Job :=
  c.free.map (fun p => .free p.1 f p.2) ++
  ((chosen n.gates c.gates).map (fun g => .wire g.width f g.id f g.rhs) ++
  ((chosen n.outputs c.outputs).map (fun g => .wire g.width f g.id f g.rhs) ++
  (if last then [] else (chosen n.next c.next).map (fun g => .wire g.width (f+1) g.id f g.rhs))))

def unroll (n : Netlist) : Nat → List Use → List Job
  | _, [] => []
  | f, c :: cs => c.jobs n f cs.isEmpty ++ unroll n (f+1) cs

structure Proof where
  uses : List Use
  depth : Nat
  steps : List Step

def jobs (n : Netlist) (uses : List Use) (pre post : List Fact) : List Job :=
  unroll n 0 uses ++ (pre.map .given ++ post.map .goal)

/-- The premises imply the goals in every window of consecutive samples. -/
def check (n : Netlist) (p : Proof) (pre post : List Fact) : Bool :=
  let r := emit p.uses.length (jobs n p.uses pre post) 1 .empty []
  r.2 && refutes r.1 p.depth p.steps

theorem unroll_true {n : Netlist} {lo top : Nat} (sh : Shape n lo top) (k : Nat) {v : Nat → Env}
    (s : Nat → Env) (u : Nat → Env) (shows : ∀ f, v f = view n (s f) (u f))
    (moves : ∀ f, s (f+1) = n.compiledStep (s f) (u f)) (cs : List Use) (f : Nat) :
    ∀ j ∈ unroll n f cs, j.Truthful k v := by
  induction cs generalizing f with
  | nil => intro j h; cases h
  | cons c cs ih =>
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨p, _, e⟩ := List.mem_map.mp h; subst e; trivial
      rcases List.mem_append.mp h with h | h
      · obtain ⟨g, m, e⟩ := List.mem_map.mp h; subst e
        simp only [Job.Truthful, shows]; exact view_gate sh _ _ (chosen_mem g m)
      rcases List.mem_append.mp h with h | h
      · obtain ⟨g, m, e⟩ := List.mem_map.mp h; subst e
        simp only [Job.Truthful, shows]; exact view_output sh _ _ (chosen_mem g m)
      · split at h
        · cases h
        · obtain ⟨g, m, e⟩ := List.mem_map.mp h; subst e
          simp only [Job.Truthful, shows, moves]; exact view_next sh _ _ (chosen_mem g m) _
    · exact ih (f+1) j h

/-- The samples of a window that starts at cycle t. -/
def from_ (n : Netlist) (s : Env) (u : Nat → Env) (t : Nat) : Nat → Env := fun f => trace n s u (t+f)

theorem check_sound {n : Netlist} {lo top : Nat} (sh : shaped n lo top = true) {p : Proof}
    {pre post : List Fact} (ok : check n p pre post = true) (s : Env) (u : Nat → Env) (t : Nat)
    (given_ : ∀ q ∈ pre, q.Holds p.uses.length (from_ n s u t)) :
    ∀ q ∈ post, q.Holds p.uses.length (from_ n s u t) := by
  simp only [check, Bool.and_eq_true] at ok
  intro q hq
  refine emit_refuted ok.1 ok.2 (v := from_ n s u t) ?_ q ?_
  · intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact unroll_true (shaped_sound sh) _ (fun f => n.compiledStateAt s u (t+f)) (fun f => u (t+f))
        (fun _ => rfl) (fun _ => rfl) _ _ j h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨p, m, e⟩ := List.mem_map.mp h; subst e; exact given_ p m
      · obtain ⟨p, _, e⟩ := List.mem_map.mp h; subst e; trivial
  · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hq))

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

/-- A circuit, the conditions assumed at every cycle, those of the first cycle, and
the invariant. The invariant is claimed from cycle `first` on. -/
structure Claim where
  always : List (Expr 1)
  start : List (Expr 1)
  first : Nat
  invariant : List (Expr 1)

/-- The surroundings respect the assumptions. -/
def Claim.Assumed (c : Claim) (n : Netlist) (s : Env) (u : Nat → Env) : Prop :=
  (∀ e ∈ c.start, e.eval (trace n s u 0) = 1) ∧ ∀ t, ∀ e ∈ c.always, e.eval (trace n s u t) = 1

/-- The invariant holds at the first d cycles that it is claimed for. -/
def Claim.base (c : Claim) (n : Netlist) (d : Nat) (p : Proof) : Bool :=
  p.uses.length == c.first + d &&
  check n p (spread [0] c.start ++ spread (List.range (c.first + d)) c.always)
    (spread ((List.range d).map (c.first + ·)) c.invariant)

/-- If it holds in d successive cycles, it holds in the next. -/
def Claim.step (c : Claim) (n : Netlist) (d : Nat) (p : Proof) : Bool :=
  p.uses.length == d + 1 &&
  check n p (spread (List.range (d+1)) c.always ++ spread (List.range d) c.invariant)
    (spread [d] c.invariant)

theorem Claim.holds {c : Claim} {n : Netlist} {lo top d : Nat} {p q : Proof}
    (sh : shaped n lo top = true) (base : c.base n d p = true) (step : c.step n d q = true)
    (s : Env) (u : Nat → Env) (h : c.Assumed n s u) (t : Nat) (late : c.first ≤ t) :
    ∀ e ∈ c.invariant, e.eval (trace n s u t) = 1 := by
  simp only [Claim.base, Claim.step, Bool.and_eq_true] at base step
  have early : ∀ j, j < d → ∀ e ∈ c.invariant, e.eval (trace n s u (c.first + j)) = 1 := by
    intro j hj
    have r := check_sound sh base.2 s u 0 (by
      intro q hq
      rcases List.mem_append.mp hq with m | m
      · refine spread_holds.mpr ?_ q m
        intro f hf e he
        rw [List.mem_singleton.mp hf]; exact h.1 e he
      · refine spread_holds.mpr ?_ q m
        intro f _ e he; exact h.2 _ e he)
    have r := spread_holds.mp r (c.first + j) (List.mem_map_of_mem (List.mem_range.mpr hj))
    intro e he
    have := r e he
    rwa [from_, Nat.zero_add] at this
  have all : ∀ j, ∀ e ∈ c.invariant, e.eval (trace n s u (c.first + j)) = 1 := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ih =>
      by_cases small : j < d
      · exact early j small
      · have r := check_sound sh step.2 s u (c.first + (j - d)) (by
          intro q hq
          rcases List.mem_append.mp hq with m | m
          · refine spread_holds.mpr ?_ q m
            intro f _ e he; exact h.2 _ e he
          · refine spread_holds.mpr ?_ q m
            intro f hf e he
            have := ih (j - d + f) (by have := List.mem_range.mp hf; omega) e he
            rwa [from_, Nat.add_assoc])
        have r := spread_holds.mp r d (List.mem_singleton.mpr rfl)
        intro e he
        have := r e he
        have eq : c.first + (j - d) + d = c.first + j := by omega
        rwa [from_, eq] at this
  have := all (t - c.first)
  have eq : c.first + (t - c.first) = t := by omega
  rwa [eq] at this

/-- Facts about a window that follow from the invariant at each of its samples. -/
def Claim.gives (c : Claim) (n : Netlist) (p : Proof) (post : List Fact) : Bool :=
  check n p (spread (List.range p.uses.length) (c.always ++ c.invariant)) post

theorem Claim.follows {c : Claim} {n : Netlist} {lo top d : Nat} {p q r : Proof} {post : List Fact}
    (sh : shaped n lo top = true) (base : c.base n d p = true) (step : c.step n d q = true)
    (gives : c.gives n r post = true) (s : Env) (u : Nat → Env) (h : c.Assumed n s u) (t : Nat)
    (late : c.first ≤ t) : ∀ f ∈ post, f.Holds r.uses.length (from_ n s u t) := by
  refine check_sound sh gives s u t (spread_holds.mpr ?_)
  intro f _ e he
  rcases List.mem_append.mp he with m | m
  · exact h.2 _ e m
  · exact Claim.holds sh base step s u h (t+f) (by omega) e m

end Verilog2Lean.Induct
