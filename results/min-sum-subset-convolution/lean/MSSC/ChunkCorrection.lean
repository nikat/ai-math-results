import MSSC.ChunkRun

/-! Prepare the payment prefix once, scan and settle. The only
writable ranges are those of the key scan and the bounded workspace. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK ExactFilter

variable {n β k q i V J H W b a d : Nat} {f g h : Table n} {m : Mem}
    {ls : List (Join.Label n)}
    (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool) (maps : Nat → MapSpec n)

local notation "st" => s.stagePlan F maps i

theorem correction_eval
    (rd : PayK.Ready s F opened maps β k q f g h i V J H W b a d (storage n ls.length) m ls)
    (whole : s.Whole F) (hk : k ≤ β) (pos : 0 < V) (width : 2*n+2*(maps i).bits+7 ≤ W)
    (bits : AxisK.digits n β q+4 ≤ W) (fits : V ≤ 2^q) (zero : m 2 = 0) (one : m 3 = 1) :
    ∃ t l, l ≤ cost st (AxisK.digits n β q) ls.length (ShiftK.answer st β k V f g h) ∧
      Eval H W correction m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 27 = ↑(count V (original s F opened maps β k f g h)) ∧
      t 55 = (original s F opened maps β k f g h).cap ∧
      (∀ j, ShiftK.stable st d j → j ≠ 55 →
        j < a ∨ d-ScoreK.offset (J-1)-3 ≤ j → t j = m j) := by
  obtain ⟨u,prepare,z,o,ready,raw,_,keep⟩ :=
    prepare_eval s F opened maps whole pos width zero one rd
  obtain ⟨t,l,time,run,z',o',ans,cap,fr⟩ :=
    finishScan_eval s F opened maps ready whole hk pos width bits fits raw
  refine ⟨_,_,Nat.add_le_add_left time _,prepare.seq run,z',o',ans,cap,?_⟩
  intro j hj ne off
  have room := rd.room
  rw [reserve_eq] at room
  have pow := Nat.two_pow_pos n
  have p₂ := Nat.two_pow_pos (maps i).bits
  have sep : PayK.payLabels n a (2^(maps i).bits) ls.length ≤ d-ScoreK.offset (J-1)-3 := by
    unfold PayK.payLabels PayK.payWeights
    omega
  refine (fr j hj ne ?_).trans (keep j hj.1.1 (off.imp (fun h => Nat.lt_of_lt_of_le h (Nat.le_add_right ..)) (Nat.le_trans sep)))
  let M := 2^(maps i).bits
  change j < scratch n a M ls.length ∨
    scratch n a M ls.length+2*(14*(ls.length+2^n)+4*ls.length+8) ≤ j
  rw [scratch_eq]
  unfold M
  omega

end MSSC.RAM.Flow.ChunkK
