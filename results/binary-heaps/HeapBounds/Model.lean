import HeapBounds.Common
import HeapBounds.Merge

/-! The cost is the uniform average of actual comparison paths on injective
rank assignments. All labels in a subtree belong to the original input. -/
namespace HeapBounds
open HeapBounds.Tree Finset

abbrev Ranks (n : ℕ) := Equiv.Perm (Fin n)

def value {n : ℕ} (σ : Ranks n) (i : ℕ) : ℕ :=
  if h : i < n then (σ ⟨i,h⟩).val else 0

def Fits (n : ℕ) (t : Tree) : Prop :=
  t.keys.Nodup ∧ ∀ i ∈ t.keys, i < n

theorem Fits.children {n x : ℕ} {l r : Tree} (h : Fits n (node x l r)) :
    Fits n l ∧ Fits n r := by
  simp only [Fits, keys, List.nodup_cons, List.nodup_append, List.mem_cons,
    List.mem_append] at *
  exact ⟨⟨h.1.2.1, fun i hi => h.2 i (.inr (.inl hi))⟩,
    ⟨h.1.2.2.1, fun i hi => h.2 i (.inr (.inr hi))⟩⟩

inductive Perfect : ℕ → Tree → Prop
  | zero : Perfect 0 nil
  | step {h x l r} : Perfect h l → Perfect h r → Perfect (h+1) (node x l r)

/-- The first h levels are full. The next is a left prefix, possibly empty or full. -/
inductive Complete : ℕ → Tree → Prop
  | zero : Complete 0 nil
  | tip {x} : Complete 0 (node x nil nil)
  | left {h x l r} : Complete h l → Perfect h r → Complete (h+1) (node x l r)
  | right {h x l r} : Perfect (h+1) l → Complete h r → Complete (h+1) (node x l r)

theorem Perfect.height {h t} (p : Perfect h t) : t.ht = h := by
  induction p with
  | zero => rfl
  | step _ _ a b => simp [ht,a,b]

theorem Perfect.count {h t} (p : Perfect h t) : t.keys.length + 1 = 2^h := by
  induction p with
  | zero => rfl
  | step _ _ a b => simp only [keys, List.length_cons, List.length_append, pow_succ]; omega

theorem Complete.size {h t} (p : Complete h t) :
    t.ht ≤ h+1 ∧ 2^h ≤ t.keys.length + 1 ∧ t.keys.length + 1 ≤ 2^(h+1) := by
  induction p with
  | zero => decide
  | tip => simp [ht, keys]
  | left _ r a =>
    have := r.count
    simp only [ht, keys, List.length_cons, List.length_append,r.height,pow_succ] at *
    omega
  | right l _ a =>
    have := l.count
    simp only [ht, keys, List.length_cons, List.length_append,l.height,pow_succ] at *
    omega

def Good (n : ℕ) (t : Tree) (p : Prog) : Prop :=
  ∀ σ : Ranks n,
    let v := value σ
    let u := p.run v
    u.shape = t.shape ∧ u.keys.Perm t.keys ∧ u.Heap v ∧ p.Uses v t.keys

noncomputable def mean (n : ℕ) (p : Prog) : ℝ :=
  (∑ σ : Ranks n, (p.cost (value σ) : ℝ)) / (Fintype.card (Ranks n) : ℝ)

theorem mean_le {n : ℕ} {p : Prog} {c : ℝ}
    (h : ∀ σ : Ranks n, (p.cost (value σ) : ℝ) ≤ c) : mean n p ≤ c := by
  unfold mean
  apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Ranks n))).mpr
  exact (sum_le_sum (s := univ) fun σ _ => h σ).trans_eq (by simp [mul_comm])

theorem mean_join {n : ℕ} {p q a : Prog} {c : ℕ}
    (h : ∀ σ : Ranks n, a.cost (value σ) ≤ p.cost (value σ) + q.cost (value σ) + c) :
    mean n a ≤ mean n p + mean n q + (c : ℝ) := by
  have hp : (0:ℝ) < Fintype.card (Ranks n) := by exact_mod_cast Fintype.card_pos
  unfold mean
  rw [← add_div, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
  have h' : ∀ σ : Ranks n, (a.cost (value σ) : ℝ) ≤
       (p.cost (value σ) : ℝ) + (q.cost (value σ) : ℝ) + (c : ℝ) :=
    fun σ => by exact_mod_cast h σ
  exact (sum_le_sum (s := univ) fun σ _ => h' σ).trans_eq
    (by simp [sum_add_distrib, mul_comm])

theorem Tree.shape_ht (t : Tree) : t.shape.ht = t.ht := by
  induction t <;> simp_all [shape, ht]

end HeapBounds
