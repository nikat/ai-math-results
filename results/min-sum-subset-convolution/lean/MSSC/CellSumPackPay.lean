import MSSC.CellSumPack
import MSSC.CellSumJoinInput

/-! The signed-pair decoder produces exactly the right-hand records
for the cell payment join. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Join

variable {n b : Nat} {m : Mem} {F : Fin n → Bool} {zs : List OrderK.Report}

theorem tagTriple_pay (F : Fin n → Bool)
    (valid : ∀ z ∈ zs, ∃ T J : Index n, z = ((T.val : Int)+1,-(J.val : Int))) :
    zs.map (tagTriple F) = zs.map (fun z => (cellIndex (tagLabel F z),0,0)) := by
  apply List.map_congr_left
  intro z hz
  obtain ⟨T,J,rfl⟩ := valid _ hz
  rw [tagTriple_eq]
  simp [tagLabel,tagKey,cellIndex,Tier.Plan.keyIndex,Nat.mod_eq_of_lt T.isLt,
    Nat.mod_eq_of_lt (Nat.and_lt_two_pow J.val (mask F).isLt)]

theorem packTags_raw (opened : Label n → Bool) (pay : Label n → Nat) (keys : List (Label n))
    (valid : ∀ z ∈ zs, ∃ T J : Index n, z = ((T.val : Int)+1,-(J.val : Int)))
    (left : OrderK.Raw m b ((keys.filter opened).map fun l => (cellIndex l,0,(pay l : Int))))
    (right : OrderK.Raw m (b+3*(keys.filter opened).length) (zs.map (tagTriple F))) :
    OrderK.Raw m b (payRaw F opened pay keys zs) := by
  rw [payRaw,← tagTriple_pay F valid]
  apply GatherK.raw_append left
  rw [List.length_map]
  exact right

end MSSC.RAM.Flow.CellSumK
