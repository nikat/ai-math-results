import MSSC.ChunkBounds

/-! Appending a permuted group transfers payment from the unvisited
suffix to the buffer. A full buffer is paid at kernel one. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK

variable {n H W d y a M w cap ans D G C : Nat} {m t : Mem}
    {xs ys zs ds : List OrderK.Report}
namespace Job
variable {P : Job n}

theorem Balance.add (h : P.Balance W D xs (ds ++ ys)) (perm : zs.Perm ds) :
    P.Balance W D (xs ++ zs) ys := by
  refine ⟨?_,?_,h.fit⟩
  · intro z hz
    rw [List.append_assoc] at hz
    exact h.good z (((perm.append_right ys).append_left xs).mem_iff.mp hz)
  · rw [bill_append,P.bill_perm perm]
    have := h.eq
    rw [bill_append] at this
    omega

theorem Balance.erase (h : P.Balance W D xs ys) :
    let G := P.M*P.ans + P.bill ys
    D = 1*G+P.bill xs ∧ P.Balance W G [] ys := by
  have eq := h.eq
  have empty : P.bill [] = 0 := rfl
  dsimp only
  refine ⟨by omega,fun z hz => h.good z (List.mem_append_right _ hz),by omega,?_⟩
  have smaller : (P.M*P.ans+P.bill ys).log2 ≤ D.log2 := by
    by_cases e : P.M*P.ans+P.bill ys = 0
    · rw [e]; exact Nat.zero_le _
    · exact (Nat.le_log2 (by omega : D ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le e) (by omega))
  exact Nat.le_trans (Nat.add_le_add_right smaller 2) h.fit

end Job
end MSSC.RAM.Flow.ChunkK
