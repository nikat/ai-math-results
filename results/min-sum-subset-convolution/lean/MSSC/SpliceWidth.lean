import MSSC.SpliceSize
import MSSC.SpliceFit

/-! The score width also accommodates every scalar in the initial
package. The input tables do not enter the stored denominator. -/
namespace MSSC.RAM.Flow.SpliceK
open Covering Covering.Bundle ArchiveK ScoreK

variable {n J β k cap u t₀ W : Nat} {ps : List (Part n)} {ρ : Roles} {h : Table n}

theorem scalars (_ok : InRange β k h) (uniform : Uniform ps ρ cap) (ne : ps ≠ [])
    (_hj : 0 < J) (len : ps.length ≤ 2^u)
    (smallMap : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t₀)
    (width : scoreWidth n β J (t₀+2*n+u) ≤ W) :
    Data W (ArchiveK.denominator ps J cap : Int) ∧ Data W ↑(J+1 : Nat) ∧
      Data W ↑(cap*(active ps).length : Nat) ∧ Data W ↑(n+β+7 : Nat) ∧ Data W (cap : Int) := by
  have limits := Bundle.caps β k h h h uniform len smallMap
  unfold scoreWidth Exact.filterWidth at width
  refine ⟨?_,ShiftK.fit (p:=J+1) (by omega) (Nat.le_of_lt Nat.lt_two_pow_self),?_,
    ShiftK.fit (p:=n+β+7) (by omega) (Nat.le_of_lt Nat.lt_two_pow_self),
    ShiftK.fit (by omega) (uniform.capacity_le ne)⟩
  · rw [denominator_eq β k h h h ρ]
    apply commonFits _ limits
    rw [List.length_cons,movers,List.length_map,List.length_range]
    omega
  · exact ShiftK.fit (by omega) (limits _ List.mem_cons_self)

end MSSC.RAM.Flow.SpliceK
