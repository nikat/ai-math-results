import Boxes
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 1500000

-- A pair of indices for which the insertion theorem applies.
def Rel (L c i u : Int) : Prop := sep c 7 (rho L i) ∧ idxPlus L c i = u

variable {L c i j u v : Int}

theorem Rel.small (hl : 41 ≤ L) (hc : 2 ≤ c) (hi : i ≤ 2) : Rel L c i i := by
  unfold Rel sep rho idxPlus
  by_cases neg : i < 0
  · simp [neg]; omega
  have e : i/L = 0 ∧ i%L = i :=
    (Int.ediv_emod_unique (by omega : 0 < L)).mpr ⟨by simp,by omega,by omega⟩
  simp [neg,e.1,e.2,show i ≤ c by omega]

theorem Rel.of_parts (hl : 41 ≤ L) (k r : Int)
    (h : 0 ≤ k ∧ 0 ≤ r ∧ r < L ∧ sep c 7 r ∧ i = k*L+r ∧ u = k*(L+2)+up c r) :
    Rel L c i u := by
  obtain ⟨hk,hr,hr',gap,ei,eu⟩ := h
  have := Int.mul_nonneg hk (show 0 ≤ L by omega)
  have q : i/L = k ∧ i%L = r := (Int.ediv_emod_unique (by omega : 0 < L)).mpr
    ⟨by rw [Int.mul_comm]; omega,hr,hr'⟩
  simp only [Rel,rho,idxPlus,if_neg (by omega : ¬i<0),q.1,q.2,gap,true_and]
  rw [Int.mul_add] at eu
  unfold up at eu
  split at eu <;> split <;> omega

-- Reserve the two places before the cut just once. Both indices
-- (before and after the advance by two) have the required preimages.
theorem rel_inv (hl : 41 ≤ L) (hc : 2 ≤ c) (he : c+7 ≤ L)
    (h : sep (c-2) 11 (rho (L+2) u)) : ∃ i, Rel L c i u ∧ Rel L c (i+2) (u+2) := by
  by_cases neg : u < 0
  · exact ⟨u,.small hl hc (by omega),.small hl hc (by omega)⟩
  let k := u/(L+2)
  let r := u%(L+2)
  let t := dn c r
  have e : k*(L+2)+r = u := by rw [Int.mul_comm]; exact Int.ediv_add_emod _ _
  have hk : 0 ≤ k := Int.ediv_nonneg (by omega) (by omega)
  have hr : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr' : r < L+2 := Int.emod_lt_of_pos _ (by omega)
  simp only [rho, if_neg neg, sep] at h
  change r ≤ c-2 ∨ c-2+11 ≤ r at h
  refine ⟨k*L+t,.of_parts hl k t ?_,?_⟩
  · unfold sep up t dn
    split <;> omega
  by_cases stay : t+2 < L
  · apply Rel.of_parts hl k (t+2)
    unfold sep up t dn at *
    split <;> omega
  · -- Wrap to residue zero or one in the next block.
    apply Rel.of_parts hl (k+1) (t+2-L)
    simp only [Int.add_mul,Int.one_mul,sep,up,t,dn] at *
    split <;> omega

theorem Rel.blocks (h : Rel L c i u) (hl : 41 ≤ L) (hi : 0 ≤ i) :
    Rel L c (i+2*L) (u+2*(L+2)) := by
  rw [Int.mul_comm 2 L]
  simp only [Rel, rho, idxPlus, if_neg (by omega : ¬i<0),
    if_neg (by omega : ¬i+L*2<0), Int.add_mul_emod_self_left,
    Int.add_mul_ediv_left i 2 (by omega : L ≠ 0)] at h ⊢
  exact ⟨h.1, by have := h.2; omega⟩

-- Within a block the order is the order of residues. Crossing a block
-- adds two to the block contribution, enough for either side of the cut.
theorem Rel.lt (a : Rel L c i u) (b : Rel L c j v) (hl : 41 ≤ L) :
    (i < j ↔ u < v) := by
  have strict {x y : Int} (h : x < y) : idxPlus L c x < idxPlus L c y := by
    have q := Int.ediv_le_ediv (by omega : 0 < L) (by omega : x ≤ y)
    have nonneg : 0 ≤ y → 0 ≤ y/L := fun hy => Int.ediv_nonneg hy (by omega)
    have same (e : x/L = y/L) : x%L < y%L := by
      have hx := Int.ediv_add_emod x L
      have hy := Int.ediv_add_emod y L
      rw [e] at hx
      omega
    unfold idxPlus
    (repeat' split) <;> omega
  rw [← a.2, ← b.2]
  refine ⟨strict,fun h => ?_⟩
  rcases Int.lt_trichotomy i j with lt|eq|gt
  · exact lt
  · rw [eq] at h; omega
  · have := strict gt; omega
end Grundy
