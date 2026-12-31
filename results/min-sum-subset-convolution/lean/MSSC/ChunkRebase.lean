import MSSC.ChunkRebaseFrame
import MSSC.ChunkRelocate

/-! Expand the compact header into the single reusable report buffer.
The directory and all later source fields are left untouched. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK PayK

variable {n β k q i V J H W b a d : Nat} {f g h : Table n} {m t : Mem}
    {ls : List (Join.Label n)}
    (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool) (maps : Nat → MapSpec n)

local notation "M" => (2^MapSpec.bits (maps i) : Nat)
local notation "L" => ls.length
local notation "dst" => tags n a M L

def relocateTime := 70

private theorem restore_units (regs : Addr H W 3) (m : Mem) :
    ∃ u, Eval H W StageK.zeroOne m u 2 ∧ u 2 = 0 ∧ u 3 = 1 ∧
      ∀ j, QuotaK.retained j → u j = m j := by
  let v := write m 2 0
  let u := write v 3 1
  have z : Eval H W (.op (.literal 2 0)) m v 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=0) (by decide)).data)
  have o : Eval H W (.op (.literal 3 1)) v u 1 :=
    .op (.literal regs (regs.down (j:=1) (by decide)).data)
  have save (j : Nat) (hj : QuotaK.retained j) : u j = m j := by
    unfold QuotaK.retained at hj
    exact (write_other (by omega) v 1).trans (write_other (by omega) m 0)
  exact ⟨u,z.seq o,by simp [u,v,write],write_same ..,save⟩

theorem relocate_ready
    (rd : PayK.Ready s F opened maps β k q f g h i V J H W b a d 0 m ls)
    (room' : reservedLimit n a M L (storage n L) ≤ d-ScoreK.offset (J-1)-3)
    (whole : s.Whole F) (pos : 0 < V) (width : 2*n+2*(maps i).bits+7 ≤ W) :
    ∃ t, Eval H W (.seq StageK.zeroOne relocate) m t (2+relocateTime) ∧
      t 2 = 0 ∧ t 3 = 1 ∧
      PayK.Ready s F opened maps β k q f g h i V J H W b a d (storage n L) t ls ∧
      (∀ j, QuotaK.retained j → j ≠ 55 →
        j < a ∨ d-ScoreK.offset (J-1)-3 ≤ j → t j = m j) := by
  have pow := Nat.two_pow_pos n
  have masks := Nat.two_pow_pos (maps i).bits
  have lo := rd.lo
  have tag := tags_eq n a M L
  have high : dst ≤ d-ScoreK.offset (J-1)-3 := by
    rw [reserve_eq] at room'
    omega
  have last := rd.far.down (j:=dst) (by rw [KeyK.within_eq]; omega)
  have hu : payWeights a M L ≤ dst := by unfold payWeights; omega
  have hr : payLabels n a M L ≤ dst := by unfold payLabels payWeights; omega
  have hf : (mask F).val ≤ dst := by have := (mask F).isLt; omega
  have dw : Data W (↑(2*n+(maps i).bits : Nat)) :=
    ShiftK.fit (p:=2*n+(maps i).bits) (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  have dg := ShiftK.fit (W:=W) (by omega) (gross_le s F opened maps β k f g h i whole pos)
  obtain ⟨v,ev,z,o,keep⟩ := restore_units (last.down (by omega)) m
  have base : 88 ≤ reservedTags n a M L 0 := by
    unfold reservedTags payTags payLabels payWeights
    omega
  have src := rd.data.transfer (t:=v) (by omega)
    (fun j hj _ => keep j (by unfold QuotaK.retained; omega))
  obtain ⟨t,run,zero,one,ptr,data,fr⟩ :=
    relocate_eval ((keep 55 (by decide)).trans rd.dst)
      ((keep 40 (by decide)).trans rd.shared.prepared.head.x)
      ((keep 41 (by decide)).trans rd.shared.prepared.head.y)
      z o src lo last hu hr hf dw dg
  have frame (j : Nat) (hj : QuotaK.retained j) (ne : j ≠ 55)
      (off : j < dst-8 ∨ dst ≤ j) := (fr j hj ne off).trans (keep j hj)
  exact ⟨_,ev.seq run,zero,one,rebase_of_frame s F opened maps rd room' ptr data frame,
    fun j hj ne outside => frame j hj ne (by omega)⟩

end MSSC.RAM.Flow.ChunkK
