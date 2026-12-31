import MSSC.ChunkClean

/-! Move the report cursor and the header without disturbing the
source, the masks or the label tape preceding the old cursor. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK PayK

variable {n β k q i V J H W b a d : Nat} {f g h : Table n} {m t : Mem}
    {ls : List (Join.Label n)}
    (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool) (maps : Nat → MapSpec n)

local notation "M" => (2^MapSpec.bits (maps i) : Nat)
local notation "L" => ls.length
local notation "dst" => tags n a M L

theorem rebase_of_frame
    (rd : PayK.Ready s F opened maps β k q f g h i V J H W b a d 0 m ls)
    (room : reservedLimit n a M L (storage n L) ≤ d-ScoreK.offset (J-1)-3)
    (ptr : t 55 = dst)
    (data : Header t dst a M (payWeights a M L) L (2*n+(maps i).bits)
      (payLabels n a M L) (gross s F opened maps β k f g h i V) (mask F).val)
    (frame : ∀ j, QuotaK.retained j → j ≠ 55 →
      j < dst-8 ∨ dst ≤ j → t j = m j) :
    PayK.Ready s F opened maps β k q f g h i V J H W b a d (storage n L) t ls := by
  have pow := Nat.two_pow_pos n
  have posM := Nat.two_pow_pos (maps i).bits
  have lo := rd.lo
  have tag := tags_eq n a M L
  have high : dst ≤ d-6 := by
    rw [reserve_eq] at room
    unfold ScoreK.offset at room
    omega
  have lab : a+M ≤ payLabels n a M L := by unfold payLabels payWeights; omega
  have stop : payLabels n a M L+2*L ≤ dst-8 := by unfold payLabels payWeights; omega
  have upper (j : Nat) (hj : d-6 ≤ j) : t j = m j :=
    frame j (by unfold QuotaK.retained; omega) (by omega) (.inr (by omega))
  have reg (j : Nat) (hj : j = 46 ∨ j = 49) : t j = m j :=
    frame j (by unfold QuotaK.retained; omega) (by omega) (.inl (by omega))
  have prev := rd.shared
  have sh : ShiftK.Shared (s.stagePlan F maps i) β k q V f g h t d := by
    refine ⟨(reg 49 (by decide)).trans prev.ptr,(upper _ (by omega)).trans prev.num,
      prev.first.change ?_,prev.second.change ?_,prev.prepared.transfer ?_,
      (reg 46 (by decide)).trans prev.modulus⟩
    · intro j hj _
      unfold ShapeK.srcA at hj
      exact upper j (by omega)
    · intro j hj _
      unfold ShapeK.srcC ShapeK.srcA at hj
      exact upper j (by omega)
    · intro j hj
      exact frame j (by unfold QuotaK.retained; omega) (by omega) (.inl (by omega))
  refine ⟨rd.keys,sh,(upper _ (by omega)).trans rd.count,(upper _ (by omega)).trans rd.ptr,
    ?_,ptr,(upper _ (by omega)).trans rd.cap,?_,data,rd.lo,rd.beginAt,room,rd.far⟩
  · apply QuotaK.tape_congr rd.masks
    intro j hj lim
    rw [maskTable_length] at lim
    change j < a+M at lim
    exact frame j (by unfold QuotaK.retained; omega) (by omega) (.inl (by omega))
  · apply rd.input.congr
    intro j hj lim
    rw [labelPairs,List.length_map] at lim
    exact frame j (by unfold QuotaK.retained; omega) (by omega) (.inl (by omega))

end MSSC.RAM.Flow.ChunkK
