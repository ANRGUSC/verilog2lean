import Verilog2Lean.Witness

/-! # Replay a failing run by evaluation

A run fixes every register at first and every input in every sample. So its
values follow by computation, without a solver. `replay` computes with natural
numbers, which Lean's kernel evaluates directly. Gates that the failure does not
need can be left out: their value is unknown, and reading it makes the check fail. -/

namespace Verilog2Lean.Witness
open Circuit Refute Blast Induct
open Sweep (run run_cons loaded results)

/-- Width and value of each known wire. Width 0 marks a wire that nobody may read. -/
abbrev Values := Trie (Nat × Nat)

def Values.True (t : Values) (e : Env) : Prop :=
  ∀ i, match t.get i with
    | none => ∀ w, e w i = 0
    | some (w, x) => (e w i).toNat = x

theorem Values.True.store {t : Values} {e : Env} (h : t.True e) (w i : Nat) (v : BitVec w) :
    Values.True (Trie.store t i (w, v.toNat)) (write e w i v.toNat) := by
  intro j
  rw [Trie.store_eq, Trie.get_put]
  by_cases q : i = j
  · subst q; simp [write]
  · have := h j
    rw [ite_eq_right q]
    have same : ∀ m, write e w i v.toNat m j = e m j := by
      intro m; unfold write; rw [ite_eq_right]; intro e; exact q (congrArg Prod.snd e)
    cases g : t.get j with
    | none => rw [g] at this; intro m; exact (same m).trans (this m)
    | some p => rw [g] at this; exact (congrArg _ (same _)).trans this

theorem Values.True.blank {t : Values} {e : Env} (h : t.True e) (w i v : Nat) :
    Values.True (Trie.store t i (0, 0)) (write e w i v) := by
  intro j
  rw [Trie.store_eq, Trie.get_put]
  by_cases q : i = j
  · subst q; rw [ite_eq_left rfl]; exact Nat.lt_one_iff.mp (BitVec.isLt _)
  · have := h j
    rw [ite_eq_right q]
    have same : ∀ m, write e w i v m j = e m j := by
      intro m; unfold write; rw [ite_eq_right]; intro e; exact q (congrArg Prod.snd e)
    cases g : t.get j with
    | none => rw [g] at this; intro m; exact (same m).trans (this m)
    | some p => rw [g] at this; exact (congrArg _ (same _)).trans this

/-! ## Expressions -/

noncomputable def choose (b : Bool) (t e : Nat) : Nat := @Bool.rec (fun _ => Nat) e t b
theorem choose_eq (b : Bool) (t e : Nat) : choose b t e = if b = true then t else e := by cases b <;> rfl

noncomputable def easy (op : Binary) : Bool :=
  @Binary.rec (fun _ => Bool) true true true true true true true true true true true false false op

/-- The number of a result from the numbers of the operands. -/
noncomputable def compute (op : Binary) (w a b : Nat) : Nat :=
  @Binary.rec (fun _ => Nat) (Nat.land a b) (Nat.lor a b) (Nat.xor a b) (Nat.mod (Nat.add a b) (Nat.pow 2 w))
    (Nat.mod (Nat.add (Nat.sub (Nat.pow 2 w) b) a) (Nat.pow 2 w)) (Nat.mod (Nat.mul a b) (Nat.pow 2 w))
    (choose (Nat.ble w b) 0 (Nat.mod (Nat.shiftLeft a b) (Nat.pow 2 w))) (Nat.shiftRight a b)
    (choose (Nat.ble (Nat.pow 2 w) (Nat.mul 2 a))
      (Nat.sub (Nat.pred (Nat.pow 2 w)) (Nat.shiftRight (Nat.sub (Nat.pred (Nat.pow 2 w)) a) b)) (Nat.shiftRight a b))
    (Nat.div a b) (Nat.mod a b) 0 0 op

/-- The order of numbers with a sign bit is the order after turning that bit. -/
noncomputable def turn (w a : Nat) : Nat := Nat.mod (Nat.add a (Nat.div (Nat.pow 2 w) 2)) (Nat.pow 2 w)

noncomputable def order (op : Cmp) (w a b : Nat) : Bool :=
  @Cmp.rec (fun _ => Bool) (Nat.beq a b) (Nat.ble (Nat.succ a) b) (Nat.ble a b)
    (Nat.ble (Nat.succ (turn w a)) (turn w b)) (Nat.ble (turn w a) (turn w b)) op

/-- Continue with the value of an expression, or fail if it reads an unknown wire. -/
noncomputable def number (t : Values) (e : Expr w) : (Nat → Bool) → Bool :=
  @Expr.rec (fun _ _ => (Nat → Bool) → Bool)
    (fun {w} i k => @Option.rec (Nat × Nat) (fun _ => Bool) (k 0)
      (fun p => @Prod.rec Nat Nat (fun _ => Bool) (fun m x => test (Nat.beq m w) (k x) false) p) (t.find i))
    (fun {_} v k => force v.toNat k)
    (fun {w} _ x k => x fun a => force (Nat.sub (Nat.pred (Nat.pow 2 w)) a) k)
    (fun {w} op _ _ x y k => x fun a => y fun b => test (easy op) (force (compute op w a b) k) false)
    (fun _ _ _ s x y k => s fun c => @Nat.rec (fun _ => Bool) (y k) (fun _ _ => x k) c)
    (fun {_ n} _ _ x y k => x fun a => y fun b => force (Nat.lor (Nat.shiftLeft a n) b) k)
    (fun {_ w} lo _ x k => x fun a => force (Nat.mod (Nat.shiftRight a lo) (Nat.pow 2 w)) k)
    (fun {w} op _ _ x y k => x fun a => y fun b => test (order op w a b) (k 1) (k 0))
    (fun {_ w} _ x k => x fun a => force (Nat.mod a (Nat.pow 2 w)) k)
    (fun {m w} _ x k => x fun a => force (Nat.add (Nat.mod a (Nat.pow 2 w))
      (choose (Nat.ble (Nat.pow 2 m) (Nat.mul 2 a)) (Nat.sub (Nat.pow 2 w) (Nat.pow 2 m)) 0)) k) w e

theorem msb_iff {w : Nat} (x : BitVec w) (pos : 0 < w) : x.msb = Nat.ble (2^w) (2*x.toNat) := by
  rw [BitVec.msb_eq_decide, Bool.eq_iff_iff, decide_eq_true_eq, Nat.ble_eq]
  have : 2^w = 2*2^(w-1) := by rw [← Nat.pow_succ']; congr 1; omega
  omega

theorem compute_eq (op : Binary) (h : easy op = true) (a b : BitVec w) : compute op w a.toNat b.toNat = (op.apply a b).toNat := by
  cases op
  case and => exact (BitVec.toNat_and ..).symm
  case or => exact (BitVec.toNat_or ..).symm
  case xor => exact (BitVec.toNat_xor ..).symm
  case add => exact (BitVec.toNat_add ..).symm
  case sub => exact (BitVec.toNat_sub ..).symm
  case mul => exact (BitVec.toNat_mul ..).symm
  case shl =>
    change choose _ _ _ = (a <<< b.toNat).toNat
    rw [choose_eq]
    split
    · next h => rw [BitVec.shiftLeft_eq_zero (Nat.le_of_ble_eq_true h)]; rfl
    · exact (BitVec.toNat_shiftLeft ..).symm
  case lshr => exact (BitVec.toNat_ushiftRight ..).symm
  case ashr =>
    change choose _ _ _ = (a.sshiftRight b.toNat).toNat
    rw [choose_eq]
    rcases Nat.eq_zero_or_pos w with z | pos
    · subst z
      have : a.toNat = 0 := Nat.lt_one_iff.mp a.isLt
      rw [this, Nat.lt_one_iff.mp (BitVec.isLt (a.sshiftRight b.toNat))]
      simp
    · rw [BitVec.toNat_sshiftRight, msb_iff a pos]; rfl
  case udiv => exact (BitVec.toNat_udiv ..).symm
  case urem => exact (BitVec.toNat_umod ..).symm
  case sdiv => cases h
  case srem => cases h

theorem turn_eq {w : Nat} (pos : 0 < w) (a : BitVec w) : (turn w a.toNat : Int) = a.toInt + (2^(w-1) : Nat) := by
  have half : 2^w = 2*2^(w-1) := by rw [← Nat.pow_succ']; congr 1; omega
  have low : a.toNat < 2^w := a.isLt
  have e : turn w a.toNat = if a.toNat < 2^(w-1) then a.toNat + 2^(w-1) else a.toNat - 2^(w-1) := by
    change (a.toNat + 2^w / 2) % 2^w = _
    have d : 2^w / 2 = 2^(w-1) := by omega
    rw [d]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [e, BitVec.toInt_eq_toNat_cond]
  rw [half] at low ⊢
  split <;> split <;> omega

theorem order_eq (op : Cmp) (a b : BitVec w) : (if order op w a.toNat b.toNat = true then 1 else 0) = (op.apply a b).toNat := by
  have lift : ∀ {p q : Bool}, p = q → (if p = true then 1 else 0) = (BitVec.ofBool q).toNat := by
    intro p q h; subst h; cases p <;> rfl
  apply lift
  have both : ∀ x y : BitVec w, (x.toInt < y.toInt ↔ turn w x.toNat < turn w y.toNat) := by
    intro x y
    rcases Nat.eq_zero_or_pos w with z | pos
    · subst z; rw [BitVec.of_length_zero (x := x), BitVec.of_length_zero (x := y)]; simp
    · have := turn_eq pos x; have := turn_eq pos y; omega
  cases op
  case eq => exact Bool.eq_iff_iff.mpr (by simp [order, BitVec.toNat_eq])
  case ult => exact Bool.eq_iff_iff.mpr (by simp [order, BitVec.ult, Nat.succ_le_iff])
  case ule => exact Bool.eq_iff_iff.mpr (by simp [order, BitVec.ule])
  case slt =>
    refine Bool.eq_iff_iff.mpr ?_
    rw [BitVec.slt, decide_eq_true_eq, both]
    exact iff_of_eq Nat.ble_eq
  case sle =>
    refine Bool.eq_iff_iff.mpr ?_
    rw [BitVec.sle, decide_eq_true_eq]
    have := both b a
    refine (iff_of_eq Nat.ble_eq).trans ?_
    omega

theorem number_sound {t : Values} {env : Env} (fits : t.True env) (e : Expr w) {k : Nat → Bool}
    (h : number t e k = true) : k (e.eval env).toNat = true := by
  induction e generalizing k with
  | @input w i =>
    change @Option.rec (Nat × Nat) (fun _ => Bool) (k 0) _ (t.find i) = true at h
    have f := fits i
    rw [Trie.find_eq] at h
    cases g : t.get i with
    | none => rw [g] at h f; rw [Expr.eval, f w]; exact h
    | some p =>
      obtain ⟨m, x⟩ := p
      rw [g] at h f
      change test (Nat.beq m w) (k x) false = true at h
      rw [test_eq] at h
      split at h
      · next q => cases Nat.eq_of_beq_eq_true q; rw [Expr.eval, f]; exact h
      · cases h
  | lit v => exact force_true h
  | inv x ih =>
    have := ih h
    rw [force_eq] at this
    rwa [Expr.eval, BitVec.toNat_not]
  | bin op x y hx hy =>
    have := hy (hx h)
    rw [test_eq] at this
    split at this
    · next q => have := force_true this; rwa [compute_eq op q] at this
    · cases this
  | mux s x y hs hx hy =>
    have := hs h
    rw [Expr.eval]
    rcases (by decide : ∀ b : BitVec 1, b = 0 ∨ b = 1) (s.eval env) with q | q
    · rw [q] at this ⊢; exact hy this
    · rw [q] at this ⊢; exact hx this
  | cat x y hx hy =>
    have := hy (hx h)
    rw [force_eq] at this
    rwa [Expr.eval, BitVec.toNat_append]
  | slice lo x ih =>
    have := ih h
    rw [force_eq] at this
    rwa [Expr.eval, BitVec.extractLsb'_toNat]
  | cmp op x y hx hy =>
    have := hy (hx h)
    rw [Expr.eval, ← order_eq]
    rw [test_eq] at this
    split at this <;> split <;> simp_all
  | zext x ih =>
    have := ih h
    rw [force_eq] at this
    rwa [Expr.eval, BitVec.toNat_setWidth]
  | @sext m w x ih =>
    have := ih h
    rw [force_eq] at this
    rw [Expr.eval, BitVec.toNat_signExtend, BitVec.toNat_setWidth]
    have same : (if x.eval env |>.msb then 2^w - 2^m else 0) =
        choose (Nat.ble (Nat.pow 2 m) (Nat.mul 2 (x.eval env).toNat)) (Nat.sub (Nat.pow 2 w) (Nat.pow 2 m)) 0 := by
      rw [choose_eq]
      rcases Nat.eq_zero_or_pos m with z | pos
      · subst z
        rw [Nat.lt_one_iff.mp (BitVec.isLt (x.eval env)), BitVec.of_length_zero (x := x.eval env)]; rfl
      · rw [msb_iff _ pos]; rfl
    rw [same]; exact this

/-! ## Samples -/

abbrev Steps := (Values → Bool) → Bool

/-- Continue with a table whose root is computed. -/
noncomputable def ready (t : Values) (k : Values → Bool) : Bool :=
  @Trie.rec _ (fun _ => Bool) (k .empty) (fun v l r _ _ => k (.node v l r)) t

theorem ready_eq (t : Values) (k : Values → Bool) : ready t k = k t := by cases t <;> rfl

noncomputable def listing (rows : List Row) : Values :=
  @List.rec Row (fun _ => Values) .empty (fun r _ t => t.store r.id (r.width, Nat.mod r.value (Nat.pow 2 r.width))) rows

theorem listing_true (rows : List Row) : (listing rows).True (env rows) := by
  induction rows with
  | nil => intro i; change ∀ w, env [] w i = 0; intro w; rfl
  | cons r rows ih =>
    have e : env (r :: rows) = fun w i => if r.id = i then BitVec.ofNat w r.value else env rows w i := by
      funext w i
      unfold env value
      by_cases h : r.id = i
      · simp [h]
      · have : (r.id == i) = false := beq_eq_false_iff_ne.mpr h
        simp [h, List.find?, this]
    intro i
    change match (Trie.store (listing rows) r.id (r.width, Nat.mod r.value (Nat.pow 2 r.width))).get i with
      | none => _ | some (w, x) => _
    rw [Trie.store_eq, Trie.get_put, e]
    by_cases h : r.id = i
    · simp [h]; rfl
    · have := ih i
      simp only [h, ite_false]
      exact this

/-- Evaluate the listed bindings in order. The numbers in `ids` come in the same order. All others stay unknown. -/
noncomputable def bank (now : Option Values) (bs : List Binding) : List Nat → Values → Steps :=
  @List.rec Binding (fun _ => List Nat → Values → Steps) (fun _ t k => k t)
    (fun b _ ih ids t k =>
      @List.rec Nat (fun _ => Bool) (ready (t.store b.id (0, 0)) fun t => ih ids t k)
        (fun i rest _ => test (Nat.beq i b.id)
          (number (@Option.rec Values (fun _ => Values) t (fun n => n) now) b.rhs fun x => ready (t.store b.id (b.width, x)) fun t => ih rest t k)
          (ready (t.store b.id (0, 0)) fun t => ih ids t k)) ids) bs

theorem bank_gates {bs : List Binding} {ids : List Nat} {t : Values} {e : Env} (h : t.True e) {k : Values → Bool}
    (ok : bank none bs ids t k = true) : ∃ t' : Values, t'.True (run bs e) ∧ k t' = true := by
  induction bs generalizing ids t e with
  | nil => exact ⟨t, h, ok⟩
  | cons b bs ih =>
    rw [run_cons]
    have skip : ready (t.store b.id (0, 0)) (fun t => bank none bs ids t k) = true →
        ∃ t' : Values, t'.True (run bs (write e b.width b.id (b.rhs.eval e).toNat)) ∧ k t' = true := by
      intro q; rw [ready_eq] at q; exact ih (h.blank _ _ _) q
    cases ids with
    | nil => exact skip ok
    | cons i rest =>
      change test (Nat.beq i b.id) _ _ = true at ok
      rw [test_eq] at ok
      split at ok
      · have := number_sound h _ ok
        rw [ready_eq] at this
        exact ih (h.store _ _ _) this
      · exact skip ok

/-- Several registers take their values from the same table. -/
theorem bank_next {bs : List Binding} {ids : List Nat} {t old : Values} {e wires : Env} (h : t.True e) (now : old.True wires)
    {k : Values → Bool} (ok : bank (some old) bs ids t k = true) :
    ∃ t' : Values, t'.True (install (bs.map Binding.source) e fun _ b => b.read wires) ∧ k t' = true := by
  induction bs generalizing ids t e with
  | nil => exact ⟨t, h, ok⟩
  | cons b bs ih =>
    change ∃ t' : Values, t'.True (install (bs.map Binding.source) (write e b.width b.id (b.rhs.eval wires).toNat) _) ∧ _
    have skip : ready (t.store b.id (0, 0)) (fun t => bank (some old) bs ids t k) = true →
        ∃ t' : Values, t'.True (install (bs.map Binding.source) (write e b.width b.id (b.rhs.eval wires).toNat) fun _ b => b.read wires) ∧ k t' = true := by
      intro q; rw [ready_eq] at q; exact ih (h.blank _ _ _) q
    cases ids with
    | nil => exact skip ok
    | cons i rest =>
      change test (Nat.beq i b.id) _ _ = true at ok
      rw [test_eq] at ok
      split at ok
      · have := number_sound now _ ok
        rw [ready_eq] at this
        exact ih (h.store _ _ _) this
      · exact skip ok

/-- All listed conditions have the value 1. -/
noncomputable def every (t : Values) (es : List (Expr 1)) (k : Bool) : Bool :=
  @List.rec (Expr 1) (fun _ => Bool) k (fun e _ ih => number t e fun x => @Nat.rec (fun _ => Bool) false (fun _ _ => ih) x) es

theorem every_sound {t : Values} {env : Env} (fits : t.True env) {es : List (Expr 1)} {k : Bool} (h : every t es k = true) :
    (∀ e ∈ es, e.eval env = 1) ∧ k = true := by
  induction es with
  | nil => exact ⟨fun _ m => (by cases m), h⟩
  | cons e es ih =>
    have := number_sound fits e h
    rcases (by decide : ∀ b : BitVec 1, b = 0 ∨ b = 1) (e.eval env) with q | q
    · rw [q] at this; cases this
    · rw [q] at this
      obtain ⟨a, b⟩ := ih this
      refine ⟨?_, b⟩
      intro x m
      rcases List.mem_cons.mp m with z | z
      · subst z; exact q
      · exact a x z

/-- Which gates, registers and outputs take part, each in the order of the circuit. -/
structure Parts where
  gates : List Nat
  registers : List Nat
  outputs : List Nat

/-- The registers of the next sample. -/
theorem ports_next {n : Netlist} {lo top : Nat} (sh : Shape n lo top) (s : Env) (u : Nat → Env) (j : Nat) :
    install (n.next.map Binding.source) (u (j+1)) (fun _ b => b.read (trace n s u j)) =
      ports n (n.compiledStateAt s u (j+1)) (u (j+1)) := by
  have key : ∀ (rows : List Binding) (base : Env) (value : Port → Nat), (∀ r ∈ rows, value r.source = (n.compiledStateAt s u (j+1) r.width r.id).toNat) →
      install (rows.map Binding.source) base (fun _ b => value b) =
        install (rows.map Binding.source) base (fun _ r => (n.compiledStateAt s u (j+1) r.width r.id).toNat) := by
    intro rows
    induction rows with
    | nil => intros; rfl
    | cons r rows ih =>
      intro base value h
      change install (rows.map Binding.source) (write base r.width r.id (value r.source)) _ =
        install (rows.map Binding.source) (write base r.width r.id (n.compiledStateAt s u (j+1) r.width r.id).toNat) _
      rw [h r List.mem_cons_self]
      exact ih _ _ fun x m => h x (List.mem_cons_of_mem _ m)
  refine key _ _ (fun b => b.read (trace n s u j)) ?_
  intro r m
  have := view_next sh (n.compiledStateAt s u j) (u j) m (u (j+1))
  rw [view_register sh _ _ m] at this
  exact congrArg BitVec.toNat this.symm

/-- Go through the samples. `start` completes the inputs of the first sample with the registers. -/
noncomputable def go (n : Netlist) (p : Parts) (always : List (Expr 1)) (goal : Expr 1) (inputs : List (List Row)) :
    (Values → Steps) → List (Expr 1) → Bool :=
  @List.rec (List Row) (fun _ => (Values → Steps) → List (Expr 1) → Bool) (fun _ _ => false)
    (fun rows rest ih start first => start (listing rows) fun t =>
      bank none n.gates p.gates t fun t => bank none n.outputs p.outputs t fun t =>
        every t first (every t always (@List.rec (List Row) (fun _ => Bool)
          (number t goal fun x => @Nat.rec (fun _ => Bool) true (fun _ _ => false) x)
          (fun _ _ _ => ih (bank (some t) n.next p.registers) []) rest))) inputs

/-- The first sample shows the listed state. -/
def begun (n : Netlist) : List Binding := n.next.map fun b => ⟨b.width, b.id, .input b.id⟩

noncomputable def Run.replay (r : Run) (n : Netlist) (p : Parts) (always start : List (Expr 1)) (goal : Expr 1) : Bool :=
  ready (listing r.state) fun t => go n p always goal r.inputs (bank (some t) (begun n) p.registers) start

theorem go_sound {n : Netlist} {lo top : Nat} (sh : Shape n lo top) {p : Parts} {always : List (Expr 1)} {goal : Expr 1}
    {s : Env} {u : Nat → Env} (inputs : List (List Row)) (j : Nat) (same : ∀ i, i < inputs.length → u (j+i) = env (inputs.getD i []))
    {start : Values → Steps} (begins : ∀ rows k, env rows = u j → start (listing rows) k = true →
      ∃ t : Values, t.True (ports n (n.compiledStateAt s u j) (u j)) ∧ k t = true)
    {first : List (Expr 1)} (h : go n p always goal inputs start first = true) :
    (∀ e ∈ first, e.eval (trace n s u j) = 1) ∧
    (∀ i, i < inputs.length → ∀ e ∈ always, e.eval (trace n s u (j+i)) = 1) ∧
    goal.eval (trace n s u (j + (inputs.length-1))) = 0 := by
  induction inputs generalizing j start first with
  | nil => cases h
  | cons rows rest ih =>
    obtain ⟨t, ht, h⟩ := begins rows _ (same 0 (Nat.succ_pos _)).symm h
    obtain ⟨t, ht, h⟩ := bank_gates ht h
    obtain ⟨t, ht, h⟩ := bank_gates ht h
    change t.True (trace n s u j) at ht
    obtain ⟨a, h⟩ := every_sound ht h
    obtain ⟨b, h⟩ := every_sound ht h
    refine ⟨a, ?_⟩
    cases rest with
    | nil =>
      refine ⟨?_, ?_⟩
      · intro i hi
        have : i = 0 := by simpa using hi
        subst this; exact b
      · have := number_sound ht goal h
        rcases (by decide : ∀ b : BitVec 1, b = 0 ∨ b = 1) (goal.eval (trace n s u j)) with q | q
        · exact q
        · rw [q] at this; cases this
    | cons next rest =>
      have h := ih (j+1) (fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact same (i+1) (Nat.succ_lt_succ hi)) (by
        intro rows k e h
        obtain ⟨t', ht', h⟩ := bank_next (listing_true rows) ht h
        refine ⟨t', ?_, h⟩
        have : install (n.next.map Binding.source) (env rows) (fun _ b => b.read (trace n s u j)) =
            ports n (n.compiledStateAt s u (j+1)) (u (j+1)) := by
          rw [e]; exact ports_next sh s u j
        rw [← this]; exact ht') h
      refine ⟨?_, ?_⟩
      · intro i hi
        cases i with
        | zero => exact b
        | succ i =>
          have := h.2.1 i (Nat.lt_of_succ_lt_succ hi)
          rwa [Nat.add_assoc, Nat.add_comm 1 i] at this
      · have := h.2.2
        have e : j + 1 + ((next :: rest).length - 1) = j + ((rows :: next :: rest).length - 1) := by simp only [List.length_cons]; omega
        rwa [e] at this

/-- A replayed run is a counterexample. -/
theorem Run.replayed {r : Run} {n : Netlist} {lo top : Nat} {p : Parts} {always start : List (Expr 1)} {goal : Expr 1}
    (sh : shaped n lo top = true) (ok : r.replay n p always start goal = true) : Fails n always start goal r.last := by
  rw [Run.replay, ready_eq] at ok
  have h := go_sound (shaped_sound sh) (s := r.s) (u := r.u) r.inputs 0 (fun i _ => by rw [Nat.zero_add]; rfl) (by
    intro rows k e h
    obtain ⟨t, ht, h⟩ := bank_next (listing_true rows) (listing_true r.state) h
    refine ⟨t, ?_, h⟩
    have : install ((begun n).map Binding.source) (env rows) (fun _ b => b.read (env r.state)) = ports n r.s (r.u 0) := by
      rw [e, begun, List.map_map]
      generalize r.u 0 = base
      unfold ports
      generalize n.next = rows
      induction rows generalizing base with
      | nil => rfl
      | cons b rows ih => exact ih _
    rw [this] at ht; exact ht) ok
  refine ⟨r.s, r.u, h.1, fun t ht e he => ?_, ?_⟩
  · have := h.2.1 t (by
      cases q : r.inputs with
      | nil => rw [q] at ok; cases ok
      | cons => rw [Run.last, q] at ht; simp only [List.length_cons] at ht ⊢; omega) e he
    rwa [Nat.zero_add] at this
  · have := h.2.2
    rwa [Nat.zero_add] at this

end Verilog2Lean.Witness
