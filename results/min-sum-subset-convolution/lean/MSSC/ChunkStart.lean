import MSSC.ChunkSpace
import MSSC.PayGenerate

/-! Read the report header without advancing the cursor. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering PayK

def start := Cmd.seq (.op (.add 38 55 2)) PayK.header

variable {n H W a M L w G : Nat} {F : Fin n → Bool} {m : Mem}

theorem start_eval (src : m 55 = tags n a M L) (zero : m 2 = 0) (one : m 3 = 1)
    (x : m 40 = ↑(132*2^n : Nat)) (y : m 41 = ↑(133*2^n : Nat))
    (read : Header m (tags n a M L) a M (payWeights a M L) L w (payLabels n a M L) G (mask F).val)
    (lo : 135*2^n ≤ a) (last : Addr H W (tags n a M L)) (dw : Data W (w : Int))
    (dg : Data W (G : Int)) :
    ∃ t, Eval H W start m t 20 ∧ t 24 = a ∧ t 25 = M ∧ t 27 = payWeights a M L ∧ t 30 = L ∧
      t 34 = payLabels n a M L ∧ t 33 = a ∧ t 28 = ↑(2^n : Nat) ∧ t 10 = 2 ∧
      (∀ j, QuotaK.retained j ∨ j = 2 ∨ j = 3 → t j = m j) := by
  have pos := Nat.two_pow_pos n
  have size := tags_eq n a M L
  have reg (j : Nat) (hj : j ≤ 79) : Addr H W j := last.down (by omega)
  let u := write m 38 (tags n a M L)
  have ptr := Eval.binary .add (m:=m) (reg 38 (by decide)) (reg 55 (by decide))
    (reg 2 (by decide)) last.data (by simp [Bin.apply,src,zero])
  have eq (j : Nat) (hj : j ≠ 38) : u j = m j := write_other hj _ _
  have data := read.transfer (by omega) (t:=u) (fun j hj _ => eq j (by omega))
  obtain ⟨t,ev,base,len,out,num,_,labels,_,_,raw,radix,two,keep⟩ :=
    header_eval (m:=u) (write_same ..) ((eq _ (by decide)).trans zero)
      ((eq _ (by decide)).trans one) ((eq _ (by decide)).trans x)
      ((eq _ (by decide)).trans y) data (by omega) last
      (last.down (j:=a) (by omega)).data (last.down (j:=M) (by omega)).data
      (last.down (j:=payWeights a M L) (by unfold payWeights; omega)).data
      (last.down (j:=L) (by omega)).data dw
      (last.down (j:=payLabels n a M L) (by unfold payLabels payWeights; omega)).data dg
      (last.down (j:=(mask F).val) (by have := (mask F).isLt; omega)).data
      (last.down (j:=2^n) (by omega)).data
  refine ⟨t,ptr.seq ev,base,len,out,num,labels,raw,radix,two,?_⟩
  intro j hj
  unfold QuotaK.retained at hj
  exact (keep _ (by unfold QuotaK.retained; omega)).trans (eq j (by omega))

end MSSC.RAM.Flow.ChunkK
