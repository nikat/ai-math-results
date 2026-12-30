module

public import ChainRecovery.Weights

/-!
# Queries planned by the known rows and their total cost
-/

@[expose] public section
noncomputable section

open Finset

namespace ChainRecovery

variable {n : ℕ}

/-- The union of precisely those bins with a positive answer. -/
def retained (bins : Finset (Row n)) (x : Row n) : Row n :=
  (bins.filter fun g => ¬Disjoint x g).biUnion id

/-- Elements that cannot be inferred from a previously identified consequence. -/
def unresolved (X : Matrix n) (i : Fin n) (U : Row n) : Row n :=
  U.filter fun k => ∀ j ∈ X i, k ∉ X j

namespace Tuning

variable (t : Tuning)

def blockSize := 2^t.N * t.L

theorem blocks_exist (n : ℕ) :
    ∃ D : Division (univ : Row n) t.blockSize,
      D.groups.card * t.blockSize ≤ n + t.blockSize := by
  have hl : 0 < t.blockSize := Nat.mul_pos (by positivity) t.hL
  obtain ⟨D,_,hd⟩ := Division.exists_uniform (univ : Row n) (fun _ => ()) hl
  have hu := card_le_univ ((univ : Row n).image fun _ => ())
  have h := hd.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)
  exact ⟨D, by simpa using h⟩

def blocks (n : ℕ) := Classical.choose (t.blocks_exist n)

theorem blocks_count (n : ℕ) :
    (t.blocks n).groups.card * t.blockSize ≤ n + t.blockSize :=
  Classical.choose_spec (t.blocks_exist n)

theorem blocks_sum (n : ℕ) :
    ∑ C ∈ (t.blocks n).groups, (C.card : ℝ) = n := by
  simpa using (t.blocks n).sum_size

theorem distribute_rect (P : Matrix n) (A B : Row n) :
    rect P A B = ∑ C ∈ (t.blocks n).groups, rect P A (B ∩ C) := by
  simp only [rect_expand]
  rw [sum_comm (s := (t.blocks n).groups)]
  apply sum_congr rfl
  intro i _
  simpa [sum_ite_mem, inter_comm] using
    (t.blocks n).distribute (fun j => if j ∈ B then arc P i j else 0)

variable (X : Matrix n)

def pool (i : Fin n) : Finset (Row n) :=
  (t.blocks n).groups.biUnion fun C => (t.screen C (t.runState C X i.val)).groups

theorem pool_agree (G : Matrix n) (i : Fin n) (h : ∀ j < i, G j = X j) :
    t.pool G i = t.pool X i := by
  apply biUnion_congr rfl
  intro C _
  rw [t.runState_agree C X G i.val h]

theorem pool_count (i : Fin n) :
    ((t.pool X i).card : ℝ) ≤ 2*n/t.L + 2^t.N := by
  have hL : (0 : ℝ) < t.L := by exact_mod_cast t.hL
  have hh := Nat.mul_le_mul_right t.L
    (show (t.pool X i).card ≤ ∑ C ∈ (t.blocks n).groups,
      (t.screen C (t.runState C X i.val)).groups.card from card_biUnion_le)
  rw [sum_mul] at hh
  have h := hh.trans (sum_le_sum (fun C _ => t.screen_count C _))
  rw [sum_add_distrib, sum_const, smul_eq_mul] at h
  have hn : ∑ C ∈ (t.blocks n).groups, C.card = n := by exact_mod_cast t.blocks_sum n
  rw [hn] at h
  have hb := h.trans (Nat.add_le_add_left (t.blocks_count n) n)
  unfold blockSize at hb
  have hb' : ((t.pool X i).card:ℝ) * t.L ≤ n + (n + 2^t.N * (t.L:ℝ)) := by
    exact_mod_cast hb
  rw [← sub_le_iff_le_add, le_div_iff₀ hL]
  linarith

def seen (i : Fin n) := retained (t.pool X i) (X i)

theorem sub_seen (i : Fin n) : X i ⊆ t.seen X i := by
  intro j hj
  have hu : j ∈ (t.blocks n).groups.biUnion id := by
    rw [(t.blocks n).covers]
    exact mem_univ _
  obtain ⟨C,hC,hjC⟩ := mem_biUnion.mp hu
  have h := (t.screen C (t.runState C X i.val)).sub_kept (X i)
    (mem_inter.mpr ⟨hj,hjC⟩)
  obtain ⟨g,hg,hjg⟩ := mem_biUnion.mp h
  obtain ⟨hg,hx⟩ := mem_filter.mp hg
  exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_biUnion.mpr ⟨C,hC,hg⟩,hx⟩,hjg⟩

theorem seen_chunk (i : Fin n) {C : Row n} (hC : C ∈ (t.blocks n).groups) :
    t.seen X i ∩ C ⊆ t.proposal C X i := by
  intro j hj
  obtain ⟨hj,hjC⟩ := mem_inter.mp hj
  obtain ⟨g,hg,hjg⟩ := mem_biUnion.mp hj
  obtain ⟨hg,hx⟩ := mem_filter.mp hg
  obtain ⟨D,hD,hg⟩ := mem_biUnion.mp hg
  have hjD := (t.screen D (t.runState D X i.val)).subset hg hjg
  have hc : D = C := by
    by_contra h
    exact disjoint_left.mp ((t.blocks n).separate hD hC h) hjD hjC
  subst D
  exact mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hg,hx⟩,hjg⟩

def paid (i : Fin n) := unresolved X i ((t.seen X i).filter fun k => k < i)

theorem paid_order (i : Fin n) (k : Fin n) (h : k ∈ t.paid X i) : k < i :=
  (mem_filter.mp (mem_filter.mp h).1).2

theorem paid_skips : Skips (t.paid X) X :=
  fun _ _ h => (mem_filter.mp h).2

theorem paid_sub (i : Fin n) : t.paid X i ⊆ t.seen X i :=
  (filter_subset _ _).trans (filter_subset _ _)

theorem paid_chunk (A B : Row n) {C : Row n} (hC : C ∈ (t.blocks n).groups) :
    rect (t.paid X) A (B ∩ C) ≤ t.L * rect X A (B ∩ C) +
    2*C.card*(t.blockSize + n*t.rate) := by
  obtain ⟨hc,hb⟩ := (t.blocks n).sizes C hC
  calc
    _ ≤ rect (t.proposal C X) A (B ∩ C) := by
      apply sum_le_sum
      intro i _
      apply Nat.cast_le.mpr
      apply card_le_card
      intro k hk
      obtain ⟨hk,hk'⟩ := mem_inter.mp hk
      exact mem_inter.mpr ⟨t.seen_chunk X i hC
        (mem_inter.mpr ⟨t.paid_sub X i hk,(mem_inter.mp hk').2⟩),hk'⟩
    _ ≤ _ := (t.proposal_rect C X A (B ∩ C) inter_subset_right hc).trans (by gcongr)

def error (n : ℕ) : ℝ := 2*t.blockSize*n + 2*t.rate*(n : ℝ)^2

theorem paid_rect (A B : Row n) :
    rect (t.paid X) A B ≤ t.L * rect X A B + t.error n := by
  rw [t.distribute_rect, t.distribute_rect X]
  refine (sum_le_sum (fun C hC => t.paid_chunk X A B hC)).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, blocks_sum]
  unfold error
  exact le_of_eq (by ring)

theorem paid_bound :
    edges (t.paid X) ≤ (n:ℝ)^2/4 + 3*(t.L+1)*t.error n := by
  have hr := t.rate_nonneg
  exact edge_bound (Nat.cast_nonneg _) (by unfold error; positivity)
    (t.paid_order X) (t.paid_skips X) (t.paid_rect X)

def rowCost (i : Fin n) := (t.pool X i).card + (t.paid X i).card

def bound (n : ℕ) : ℝ :=
  (n:ℝ)^2/4 + (2/t.L + 6*(t.L+1)*t.rate)*n^2 +
    (2^t.N + 6*(t.L+1)*t.blockSize)*n

theorem cost_bound :
    ((∑ i, t.rowCost X i : ℕ) : ℝ) ≤ t.bound n := by
  simp only [rowCost, Nat.cast_sum, Nat.cast_add, sum_add_distrib]
  refine (add_le_add (sum_le_sum fun i _ => t.pool_count X i) (t.paid_bound X)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, error, bound]
  exact le_of_eq (by ring)

end Tuning

end ChainRecovery
