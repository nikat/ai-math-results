import MSSC.ChunkPrepare
import MSSC.StageBasis

/-! A fresh payment reader needs the constants zero and one. Restoring
them leaves every register and tape used by the source unchanged. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier

variable {n β k q i V J H W b a d : Nat} {f g h : Table n} {m : Mem}
    {ls : List (Join.Label n)}
    (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool) (maps : Nat → MapSpec n)

theorem clean_eval
    (rd : PayK.Ready s F opened maps β k q f g h i V J H W b a d (storage n ls.length) m ls) :
    ∃ u, Eval H W StageK.zeroOne m u 2 ∧ u 2 = 0 ∧ u 3 = 1 ∧
      PayK.Ready s F opened maps β k q f g h i V J H W b a d (storage n ls.length) u ls ∧
      (∀ j, QuotaK.retained j → u j = m j) := by
  have regs := rd.far.down (j:=3) (by rw [KeyK.within_eq]; have := Nat.two_pow_pos n; omega)
  let v := write m 2 0
  let u := write v 3 1
  have z : Eval H W (.op (.literal 2 0)) m v 1 :=
    .op (.literal (regs.down (by decide)) (regs.down (j:=0) (by decide)).data)
  have o : Eval H W (.op (.literal 3 1)) v u 1 :=
    .op (.literal regs (regs.down (j:=1) (by decide)).data)
  have save (j : Nat) (hj : QuotaK.retained j) : u j = m j := by
    unfold QuotaK.retained at hj
    exact (write_other (by omega) v 1).trans (write_other (by omega) m 0)
  exact ⟨u,z.seq o,by simp [u,v,write],write_same ..,
    (ready_of_frame s F opened maps rd (t:=u) (fun j hj _ => save j hj)).1,save⟩

end MSSC.RAM.Flow.ChunkK
