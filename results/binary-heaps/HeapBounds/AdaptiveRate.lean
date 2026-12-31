import HeapBounds.SparseBudget
import HeapBounds.EditionTwo
import HeapBounds.SiftAll

/-! The two theorems of the second edition, with no free order
instances and with the sharper perfect-tree allowance. -/
namespace HeapBounds
open Filter Topology Truncation Concrete
noncomputable section

theorem finite_certificate_v2 :
    Antitone Sift.rate ∧
    Tendsto (fun n : ℕ => optCost n / (n:ℝ)) atTop (𝓝 (sInf {c : ℝ | Achievable c})) ∧
    sInf (Set.range Sift.rate) = sInf {c : ℝ | Achievable c} ∧
    (∀ n : ℕ, sInf {c : ℝ | Achievable c} * (n+1) ≤
      optCost n + pathBound (n+1).log2) ∧
    ∀ b : ℝ,
      (sInf {c : ℝ | Achievable c} < b ↔
        ∃ (k : ℕ) (s : Tree) (p : Prog), Perfect k s ∧ Fits s.keys.length s ∧
          Good s.keys.length s p ∧ mean s.keys.length p + Sift.reserve k < b * (2:ℝ)^k) ∧
      (sInf {c : ℝ | Achievable c} < b ↔ ∃ n, PathTest b n) ∧
      (sInf {c : ℝ | Achievable c} < b → ∀ᶠ n in atTop, PathTest b n) := by
  have bd : BddBelow (Set.range Sift.rate) :=
    ⟨_,by rintro _ ⟨k,rfl⟩; exact Sift.lower k⟩
  refine ⟨Sift.decreasing,optCost_per_key_limit,?_,finite_certificates.2.2.2.1,
    fun b => ⟨Sift.criterion b,(finite_certificates.2.2.2.2 b).2⟩⟩
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds Sift.rate_limit
    (Eventually.of_forall fun k => csInf_le bd ⟨k,rfl⟩))
    (le_csInf (Set.range_nonempty _) (by rintro _ ⟨k,rfl⟩; exact Sift.lower k))

open Inventory Inventory.Lower.Sorting Inventory.Pairing ConcreteRun

@[instance_reducible] private def inOrder (α : Type) [Fintype α] : LinearOrder α :=
  LinearOrder.lift' (Fintype.equivFin α) (Fintype.equivFin α).injective

theorem adaptive_v2 :
    coefficient ∈ Set.Icc (1.5189763059147676622 : ℝ) 1.5189763059149868007 ∧
    (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
      Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 coefficient)) ∧
    sInf {c : ℝ | Achievable c} ≤ coefficient ∧
    coefficient < 1.518976305915 ∧
    ∀ᶠ k in atTop, (∃ (s : Tree) (p : Prog), Perfect k s ∧ Fits s.keys.length s ∧
      Good s.keys.length s p ∧ mean s.keys.length p + Sift.reserve k < 1.518976305915*2^k) ∧
      ∀ n, ∃ q : Prog, AdmissibleAt n q ∧ mean n q ≤ 1.518976305915*n+(2:ℝ)^k := by
  obtain ⟨e,r,_,b,l,_⟩ := adaptive_sharp
  refine ⟨e,r,b,l,?_⟩
  filter_upwards [@SparseBudget.eventual (@inOrder Lower.Sorting.State alphabet)
    (@inOrder layer5.S Routed.states) (@inOrder layer6.S s6) (@inOrder layer7.S s7) _ l] with k h
  obtain ⟨⟨s,p,hs,fs,g,_,test⟩,all⟩ := h
  have le : (Sift.reserve k:ℝ) ≤ 2*((k:ℝ)+1) := by exact_mod_cast Sift.reserve_le k
  refine ⟨⟨s,p,hs,fs,g,by linarith only [test,le]⟩,fun n => ?_⟩
  obtain ⟨i,t,q,a,f,len,u,c⟩ := all n
  exact ⟨q,⟨i,t,a,f,len,u⟩,c⟩

end
end HeapBounds
