import MSSC.PackProfileDispatch

/-! Move from the two nested loops over ranks and row batches to
the three counts for the full prefix. The sum over actual targets
uses the exact partition from the correctness proof. -/
namespace MSSC.Edition2.Dense
open Block Masks Combinations Covering.Quota

theorem total_fin {n : ℕ} (f : Fin n → ℤ) :
    total n f = ∑ i, f i := by
  have e : (List.finRange n).map f = List.ofFn f := by
    apply List.ext_getElem (by simp)
    intro i h k
    simp
  rw [total,Pack.accum,e,List.sum_ofFn]

private theorem nsum_range (f : ℕ → ℕ) (n : ℕ) :
    nsum f n = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [nsum]
  | succ n ih => rw [nsum,ih,Finset.sum_range_succ]

namespace Dispatch
variable {m d r : ℕ} {p : Sheet m d r} (s : Dispatch p)

theorem mask_sum (f : Orbit → ℕ) :
    (∑ j : s.Group, f (s.q j)) =
      Outer.total s.v.z (p.L.t*s.v.b) s.v.e s.v.t f := by
  rw [Outer.total,nsum_range,← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => s.mask j) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro j _
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (unrank_lt j.isLt),unrank_ones j.isLt⟩
  · intro i _ j _ h
    exact Fin.ext ((rank_unrank i.isLt).symm.trans
      ((congrArg (rank s.v.z.n s.v.z.j) h).trans (rank_unrank j.isLt)))
  · intro x hx
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    have lt := Finset.mem_range.mp a
    exact ⟨⟨_,rank_lt lt b⟩,Finset.mem_univ _,unrank_rank lt b⟩

theorem batch_sum :
    (∑ j : s.Group, s.batches j) =
      Outer.batches s.v.z (p.L.t*s.v.b) s.v.e s.v.t s.u :=
  s.mask_sum (fun q => q.chunks s.u)

theorem live_sum :
    (∑ j : s.Group, ∑ k : s.Batch j, (s.parcel j k).live) =
      Outer.rows s.v.z (p.L.t*s.v.b) s.v.e s.v.t := by
  rw [Outer.rows,← s.mask_sum]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ _ : Fin (s.batches j), (s.q j).live s.u) = _
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  exact (s.q j).partition s.u

theorem target_sum :
    (∑ j : s.Group, ∑ k : s.Batch j, (s.parcel j k).nTargets) = s.v.cellCount := by
  have h := s.sum (fun _ => 1)
  simp only [total_fin,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

theorem target_bound (j : s.Group) (k : s.Batch j) :
    (s.parcel j k).nTargets ≤ s.v.cellCount := by
  rw [← s.target_sum]
  exact (Finset.single_le_sum (f:=fun i : s.Batch j => (s.parcel j i).nTargets)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)).trans
      (Finset.single_le_sum (f:=fun i : s.Group => ∑ x : s.Batch i, (s.parcel i x).nTargets)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))

end Dispatch
end MSSC.Edition2.Dense
