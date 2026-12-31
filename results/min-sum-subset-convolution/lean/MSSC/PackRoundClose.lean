import MSSC.PackRoundCloseTest

/-! At most one live cell is charged to each false event. A completed
stage therefore halves the number of open cells, even if the test
closed some cells without accepting any cut. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter.Packed

variable {C K n : Nat} {g : DataSet C K} {cs : List Lane}
    {live : Fin C → Bool} {κ : Fin C → Nat} {N X Y Z : Fin C → Int}

structure Transition (live done next : Fin C → Bool) : Prop where
  split : ∀ c, live c = (done c || next c)
  disjoint : ∀ c, done c = true → next c = false
  half : 2 * pop next ≤ pop live

theorem Transition.balance {done next : Fin C → Bool}
    (h : Transition live done next) (c : Fin C) :
    (if done c then 1 else 0 : Nat) + (if next c then 1 else 0) =
      if live c then 1 else 0 := by
  rw [h.split c]
  cases p : done c
  · simp
  · simp [h.disjoint c p]

namespace Closes
variable (h : Closes g cs live κ N X Y Z)
include h

theorem pop_next :
    pop (nextLive live N X Y Z) ≤ Select.total (active g cs live) := by
  apply Int.ofNat_le.mp
  rw [← over_one,total_eq]
  apply over_le
  intro c
  by_cases keep : nextLive live N X Y Z c = true
  · obtain ⟨on,pos⟩ := h.open_iff.mp keep
    simpa only [keep,on,ite_true] using pos
  · have := false_nonneg g cs c
    rw [ite_eq_right keep]
    split
    · exact this
    · exact Int.le_refl _

theorem half (s : Stage g live n (jMax n K) cs) :
    2 * pop (nextLive live N X Y Z) ≤ pop live := by
  apply Nat.le_trans (Nat.mul_le_mul_left 2 h.pop_next)
  by_cases pos : 0 < K
  · exact s.half pos
  · have a := false_le g cs live
    rw [show K * pop live = 0 by rw [show K = 0 by omega,Nat.zero_mul]] at a
    omega

theorem transition (s : Stage g live n (jMax n K) cs) :
    Transition live (closed live N X Y Z) (nextLive live N X Y Z) := by
  refine ⟨?_,?_,h.half s⟩
  · intro c
    by_cases z : X c + Y c - Z c * N c = 0 <;> simp [closed,nextLive,z]
  · intro c done
    have a := (h.closed_iff.mp done).2
    apply Bool.eq_false_iff.mpr
    intro keep
    have b := (h.open_iff.mp keep).2
    omega

end Closes
end MSSC.Edition2.Rounds
