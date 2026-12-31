import HeapBounds.Sift
import HeapBounds.Transfer

/-! Combine two optimal subprograms without any distributional
assumption on the heaps they produce. -/
namespace HeapBounds.Sift
open HeapBounds.Tree

def glue (x : ℕ) (p q : Prog) :=
  p.bind fun l => q.bind fun r => insert x l r

def price (h : ℕ) := h + bits h

theorem glue_spec {n : ℕ} {l r : Tree} {p q : Prog} (x : ℕ)
    (hp : Good n l p) (hq : Good n r q) :
    Good n (node x l r) (glue x p q) ∧
      mean n (glue x p q) ≤ mean n p + mean n q + price (max l.ht r.ht) := by
  have spec (σ : Ranks n) :
      (glue x p q).run (value σ) = (join x p q).run (value σ) ∧
      (glue x p q).cost (value σ) ≤ p.cost (value σ) + q.cost (value σ) +
        price (max l.ht r.ht) ∧ (glue x p q).Uses (value σ) (node x l r).keys := by
    obtain ⟨a,b,c,d⟩ := hp σ
    obtain ⟨e,f,g,h⟩ := hq σ
    have lo : l.keys ⊆ (node x l r).keys := fun i hi => by simp [keys,hi]
    have ro : r.keys ⊆ (node x l r).keys := fun i hi => by simp [keys,hi]
    have sub : (p.run (value σ)).keys ++ (q.run (value σ)).keys ⊆ (node x l r).keys := by
      intro i hi
      rcases List.mem_append.mp hi with l | r
      · exact lo (b.subset l)
      · exact ro (f.subset r)
    obtain ⟨eq,cost,use⟩ := insert_spec c g (show x ∈ (node x l r).keys by simp [keys]) sub
    have hl := congrArg Tree.ht a
    have hr := congrArg Tree.ht e
    simp only [shape_ht] at hl hr
    simp only [glue,join,Prog.run_bind,Prog.cost_bind]
    refine ⟨eq,?_,Prog.uses_bind _ _ _ _ (Prog.uses_mono _ _ _ _ d lo)
      (Prog.uses_bind _ _ _ _ (Prog.uses_mono _ _ _ _ h ro) use)⟩
    rw [hl,hr] at cost
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_left cost _
  refine ⟨?_,mean_join fun σ => (spec σ).2.1⟩
  intro σ
  obtain ⟨a,b,c,_⟩ := (join_spec x hp hq).1 σ
  exact ⟨(congrArg Tree.shape (spec σ).1).trans a,(spec σ).1.symm ▸ b,
    (spec σ).1.symm ▸ c,(spec σ).2.2⟩

theorem combine {n l r b c d} (x : ℕ) (a : Budget n l b) (e : Budget n r c)
    (h : b+c+price (max l.ht r.ht) ≤ (d:ℝ)) : Budget n (node x l r) d := by
  obtain ⟨p,hp,hb⟩ := a
  obtain ⟨q,hq,hc⟩ := e
  obtain ⟨g,j⟩ := glue_spec x hp hq
  exact ⟨_,g,by linarith⟩

theorem bits_mono : Monotone bits := by
  intro i j le
  by_cases z : i = 0
  · simp [bits,z]
  have nz : j ≠ 0 := by omega
  simp only [bits,ite_eq_right z,ite_eq_right nz,Nat.succ_le_succ_iff]
  exact (Nat.le_log2 nz).mpr (Nat.le_trans (Nat.log2_self_le z) le)

theorem bits_le (k : ℕ) : bits k ≤ k := by
  by_cases z : k = 0
  · simp [bits,z]
  simp only [bits,ite_eq_right z]
  exact (Nat.log2_lt z).mpr Nat.lt_two_pow_self

theorem bits_succ (k : ℕ) : bits (k+1) ≤ bits k + 1 := by
  have h := bits_bound k
  have lt : k+1 < 2^(bits k+1) := by rw [Nat.pow_succ]; omega
  exact (show bits (k+1) = (k+1).log2+1 from ite_eq_right (Nat.succ_ne_zero k)).trans_le
    ((Nat.log2_lt (Nat.succ_ne_zero _)).mpr lt)

def reserve (k : ℕ) := price k + 2

theorem reserve_le (k : ℕ) : reserve k ≤ 2*(k+1) := by
  unfold reserve price
  have := bits_le k
  omega

theorem reserve_step (k : ℕ) : price k + reserve (k+1) ≤ 2*reserve k := by
  unfold reserve price
  have := bits_succ k
  omega

end HeapBounds.Sift
