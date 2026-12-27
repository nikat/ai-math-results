import Boxes
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 1500000

-- t is the amount of room reserved on the left for a future advance.
def Rel (L c t i u : Int) : Prop :=
  (i < 0 ∧ u=i) ∨ ∃ k r : Int, 0 ≤ k ∧ 0 ≤ r ∧ r < L ∧
    (r+t ≤ c ∨ c+7 ≤ r) ∧ i=k*L+r ∧ u=k*(L+2)+up c r

variable {L c t i j u v : Int}

theorem rel_inv (hl : 49 ≤ L) (hc : 2 ≤ c) (he : c+7 ≤ L)
    (h : sep (c-2) 11 (rho (L+2) u)) : ∃ i, Rel L c 2 i u := by
  by_cases neg : u < 0
  · exact ⟨u,Or.inl ⟨neg,rfl⟩⟩
  simp only [rho, if_neg neg, sep] at h
  let r := u%(L+2)
  let k := u/(L+2)
  have e : k*(L+2)+r = u := by rw [Int.mul_comm]; exact Int.ediv_add_emod _ _
  have r1 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have r2 : r < L+2 := Int.emod_lt_of_pos _ (by omega)
  have k0 : 0 ≤ k := Int.ediv_nonneg (by omega) (by omega)
  change r ≤ c-2 ∨ c-2+11 ≤ r at h
  refine ⟨k*L+dn c r, Or.inr ⟨k,dn c r,k0,?_⟩⟩
  unfold up dn
  (repeat' split) <;> omega

theorem Rel.relax (h : Rel L c 2 i u) : Rel L c 0 i u := by
  rcases h with h|⟨k,r,a,b,d,g,e,f⟩
  · exact .inl h
  · exact .inr ⟨k,r,a,b,d,by omega,e,f⟩

theorem Rel.nonneg (h : Rel L c t i u) (hl : 49 ≤ L) : 0 ≤ i ↔ 0 ≤ u := by
  rcases h with h|⟨k,r,a,b,d,g,e,f⟩
  · omega
  have z := Int.mul_nonneg a (show 0 ≤ L by omega)
  rw [Int.mul_add] at f
  unfold up at f
  split at f <;> omega

theorem Rel.low (h : Rel L c t i u) (hl : 49 ≤ L) (hu : -10 ≤ u) : -10 ≤ i := by
  have := h.nonneg hl
  rcases h with h|⟨k,r,a,b,d,g,e,f⟩
  · omega
  have := Int.mul_nonneg a (show 0 ≤ L by omega)
  omega

theorem Rel.insert (h : Rel L c 0 i u) (hl : 49 ≤ L) (hc : 2 ≤ c) :
    sep c 7 (rho L i) ∧ idxPlus L c i = u := by
  unfold sep rho idxPlus
  rcases h with h|⟨k,r,a,b,d,g,e,f⟩
  · simp only [if_pos h.1]; omega
  have := Int.mul_nonneg a (show 0 ≤ L by omega)
  have q : i/L = k ∧ i%L = r := (Int.ediv_emod_unique (by omega : 0 < L)).mpr
    ⟨by rw [Int.mul_comm]; omega,b,d⟩
  rw [if_neg (by omega : ¬i<0),if_neg (by omega : ¬i<0),q.1,q.2]
  rw [Int.mul_add] at f
  unfold up at f
  split at f <;> split <;> omega

theorem Rel.step2 (h : Rel L c 2 i u) (hl : 49 ≤ L) (hc : 2 ≤ c) (he : c+7 ≤ L)
    (p : Int) (hp : 0 ≤ p) (hp' : p ≤ 2) : Rel L c 0 (i+p) (u+p) := by
  rcases h with h|⟨k,r,a,b,d,g,e,f⟩
  · by_cases hn : i+p < 0
    · exact .inl ⟨hn,by omega⟩
    · refine .inr ⟨0,i+p,by decide,by omega,by omega,by omega,by simp,?_⟩
      simp only [Int.zero_mul, Int.zero_add, up, if_pos (by omega : i+p ≤ c)]
      omega
  by_cases wrap : L ≤ r+p
  · refine .inr ⟨k+1,r+p-L,by omega,by omega,by omega,by omega,?_,?_⟩
    · rw [Int.add_mul,Int.one_mul]; omega
    · rw [Int.add_mul,Int.one_mul]
      simp only [up, if_pos (by omega : r+p-L ≤ c)]
      rw [show up c r = r+2 by unfold up; split <;> omega] at f
      omega
  · refine .inr ⟨k,r+p,a,by omega,by omega,by omega,by omega,?_⟩
    unfold up at f ⊢
    split at f <;> split <;> omega

theorem Rel.blocks (h : Rel L c 0 i u) (hi : 0 ≤ i) :
    Rel L c 0 (i+2*L) (u+2*(L+2)) := by
  rcases h with h|⟨k,r,a,b,d,g,e,f⟩
  · omega
  exact .inr ⟨k+2,r,by omega,b,d,g,by rw [Int.add_mul]; omega,by rw [Int.add_mul]; omega⟩

theorem ordered {k m r s : Int} (hl : 0 < L) (b : 0 ≤ r) (d : r < L) (b' : 0 ≤ s) (d' : s < L) :
    (k*L+r < m*L+s ↔ k < m ∨ (k = m ∧ r < s)) := by
  have f : k < m → k*L+L ≤ m*L := by
    intro h
    have := Int.mul_le_mul_of_nonneg_right (by omega : k+1 ≤ m) (show 0 ≤ L by omega)
    rw [Int.add_mul,Int.one_mul] at this
    exact this
  have g : m < k → m*L+L ≤ k*L := by
    intro h
    have := Int.mul_le_mul_of_nonneg_right (by omega : m+1 ≤ k) (show 0 ≤ L by omega)
    rw [Int.add_mul,Int.one_mul] at this
    exact this
  have h : k=m → k*L=m*L := fun e => by rw [e]
  omega

theorem Rel.lt (h : Rel L c 0 i u) (h' : Rel L c 0 j v) (hl : 49 ≤ L) :
    (i < j ↔ u < v) := by
  have a := h.nonneg hl
  have b := h'.nonneg hl
  rcases h with h|⟨k,r,k0,r0,dr,gr,e,f⟩ <;> rcases h' with h'|⟨m,s,m0,s0,ds,gs,e',f'⟩
  · omega
  · have := Int.mul_nonneg m0 (show 0 ≤ L by omega); omega
  · have := Int.mul_nonneg k0 (show 0 ≤ L by omega); omega
  have ar : 0 ≤ up c r ∧ up c r < L+2 := by unfold up; split <;> omega
  have as' : 0 ≤ up c s ∧ up c s < L+2 := by unfold up; split <;> omega
  rw [e,e',f,f',ordered (by omega) r0 dr s0 ds,ordered (by omega) ar.1 ar.2 as'.1 as'.2]
  have hs : r < s ↔ up c r < up c s := by unfold up; (repeat' split) <;> omega
  rw [hs]

theorem Rel.high (h : Rel L c 0 i u) (hl : 49 ≤ L) (hc : 2 ≤ c) (hu : u < 6*(L+2)) : i < 6*L := by
  have e : Rel L c 0 (6*L) (6*(L+2)) :=
    .inr ⟨6,0,by decide,by decide,by omega,by omega,by omega,by simp [up,show 0 ≤ c by omega]⟩
  exact (h.lt e hl).mpr hu

theorem Rel.two (h : Rel L c 0 i u) (hl : 49 ≤ L) (hc : 2 ≤ c) (hu : 2 ≤ u) : 2 ≤ i := by
  have e : Rel L c 0 2 2 :=
    .inr ⟨0,2,by decide,by decide,by omega,by omega,by simp,by simp [up,hc]⟩
  have := h.lt e hl
  omega

end Grundy
