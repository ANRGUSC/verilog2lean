namespace KernelAIG
abbrev S := (Nat → Bool) → Bool
def z : S := fun _ => false
def o : S := fun _ => true
def a (x y : S) : S := fun i => x i && y i
def n (x : S) : S := fun i => !(x i)
def m (k : Nat) (l h : S) : S := fun i => if i k then h i else l i
theorem refl (x : S) : x = x := rfl
theorem zz (x : S) : a z x = z := rfl
theorem zright (x : S) : a x z = z := by funext i; simp [a,z]
theorem ol (x : S) : a o x = x := rfl
theorem oright (x : S) : a x o = x := by funext i; simp [a,o]
theorem same (x : S) : a x x = x := by funext i; simp [a]
theorem flip (x y v : S) (p : a x y = v) : a y x = v := by
  rw [← p]; funext i; exact Bool.and_comm _ _
theorem dropL (x y : S) (p : x = z) : a x y = z := p ▸ zz y
theorem dropR (x y : S) (p : y = z) : a x y = z := p ▸ zright x
theorem both (x y u v r : S) (p : x = u) (q : y = v) (h : a u v = r) : a x y = r := by
  rw [p,q,h]
theorem neg (x u v : S) (p : x = u) (q : n u = v) : n x = v := by rw [p,q]
theorem nz : n z = o := rfl
theorem no : n o = z := rfl
theorem nm (k : Nat) (l h u v : S) (p : n l = u) (q : n h = v) :
    n (m k l h) = m k u v := by
  rw [← p, ← q]; funext i; by_cases t : i k = true <;> simp [n,m,t]
theorem mm (k : Nat) (l h u v b c : S) (p : a l u = b) (q : a h v = c) :
    a (m k l h) (m k u v) = m k b c := by
  rw [← p, ← q]; funext i; simp [m,a]; split <;> rfl
theorem ml (k : Nat) (l h u b c : S) (p : a l u = b) (q : a h u = c) :
    a (m k l h) u = m k b c := by
  rw [← p, ← q]; funext i; simp [m,a]; split <;> rfl
theorem mr (k : Nat) (l u v b c : S) (p : a l u = b) (q : a l v = c) :
    a l (m k u v) = m k b c := by
  rw [← p, ← q]; funext i; simp [m,a]; split <;> rfl
theorem collapse (k : Nat) (x y b : S) (p : a x y = m k b b) : a x y = b := by
  rw [p]; funext i; simp [m]
def Le (x y : S) : Prop := ∀ i, x i = true → y i = true
theorem low (x : S) : Le z x := by simp [Le,z]
theorem high (x : S) : Le x o := by simp [Le,o]
theorem hit (x : S) : Le x x := fun _ h => h
theorem inv (x y v : S) (p : Le x y) (q : n y = v) : Le v (n x) := by
  rw [← q]; intro i; specialize p i; simp [n]; grind
theorem inv' (x y v : S) (p : Le x y) (q : n x = v) : Le (n y) v := by
  rw [← q]; intro i; specialize p i; simp [n]; grind
theorem lo (x y u v r : S) (p : Le u x) (q : Le v y) (h : a u v = r) : Le r (a x y) := by
  rw [← h]; intro i; simp [a]; exact fun h g => ⟨p i h,q i g⟩
theorem hi (x y u v r : S) (p : Le x u) (q : Le y v) (h : a u v = r) : Le (a x y) r := by
  rw [← h]; intro i; simp [a]; exact fun h g => ⟨p i h,q i g⟩
theorem killL (x y : S) (p : Le x z) : Le (a x y) z := by
  intro i; simp [a]; exact fun h _ => p i h
theorem killR (x y : S) (p : Le y z) : Le (a x y) z := by
  intro i; simp [a]; exact fun _ h => p i h
theorem pin (x y : S) (p : Le y x) (q : Le x y) : x = y := by
  funext i; specialize p i; specialize q i; cases e : x i <;> cases f : y i <;> simp_all
theorem join (x y v : S) (p : x = v) (q : y = v) : x = y := p.trans q.symm
end KernelAIG
