import ClockSpectra.WeightListCases

/-! The five primitive unequal weights for the critical irreducible list. -/
namespace ClockSpectra.WeightList
open Profile
variable {P : Rules} {q : Letter → Nat}

theorem System.ratio (h : System P q) (h0 : q 0 ≤ q 1) (h1 : q 1 ≤ q 2) :
    ∃ v ∈ weights, ∃ k : Nat, 0 < k ∧ ∀ i, q i = k * atIndex v i := by
  have hp := h.pos 0
  rcases h.cases_sorted h0 h1 with e|e|e|e|e
  · refine ⟨(1,1,2),by decide,q 0,hp,fun i => ?_⟩
    rcases three i with rfl|rfl|rfl <;> simp [atIndex] <;> omega
  · refine ⟨(1,2,2),by decide,q 0,hp,fun i => ?_⟩
    rcases three i with rfl|rfl|rfl <;> simp [atIndex] <;> omega
  · refine ⟨(1,2,3),by decide,q 0,hp,fun i => ?_⟩
    rcases three i with rfl|rfl|rfl <;> simp [atIndex] <;> omega
  · refine ⟨(1,2,4),by decide,q 0,hp,fun i => ?_⟩
    rcases three i with rfl|rfl|rfl <;> simp [atIndex] <;> omega
  · refine ⟨(2,3,4),by decide,q 0 / 2,by omega,fun i => ?_⟩
    rcases three i with rfl|rfl|rfl <;> simp [atIndex] <;> omega

theorem System.primitive (h : System P q) (h0 : q 0 ≤ q 1) (h1 : q 1 ≤ q 2) :
    ∃ v ∈ weights, ∀ i, Prune.mass (atIndex v) (P i) = 2 * atIndex v i := by
  obtain ⟨v,hv,k,hk,hq⟩ := h.ratio h0 h1
  refine ⟨v,hv,fun i => Nat.eq_of_mul_eq_mul_left hk ?_⟩
  have he := h.eqn i
  rw [show q = fun j => k * atIndex v j from funext hq,Prune.scale,
    Nat.mul_left_comm 2 k] at he
  exact he

theorem complete (h : Decision.Residual P) (hc : Pump.connected P = true) :
    ∃ i j : Fin 3, ∃ v ∈ weights, Pump.connected (NonErase.normalize P (i,j)) = true ∧
      ∀ k, Prune.mass (atIndex v) (NonErase.normalize P (i,j) k) = 2 * atIndex v k := by
  obtain ⟨i,j,q,hs,h0,h1⟩ := (system h hc).sorted
  obtain ⟨v,hv,he⟩ := hs.primitive h0 h1
  exact ⟨i,j,v,hv,hs.connected,he⟩

end ClockSpectra.WeightList
