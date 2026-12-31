import MSSC.ChunkFlushCore
import MSSC.ChunkReset
import MSSC.ChunkBatch

/-! Consume a bounded block of reports. The current dense residual is
kept in the header. The final call also applies the kernel division. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK

variable {n H W a M u r q w D G d cap : Nat} {m : Mem}
    (final : Bool) (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (pay : Join.Label n → Nat) (ls : List (Join.Label n)) (zs : List OrderK.Report)

def flush := Cmd.seq PayK.reset
  (.seq PayK.header (.seq (worker final) (finish final)))

theorem flush_eval (keys : ls.Perm ((s.cellKeys F).filter opened))
    (positive : ∀ l, 0 < pay l) (bound : ∀ l, pay l ≤ 2^w)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ s.cellKeys F)
    (valid : ∀ z ∈ zs, ∃ T J : Index n, z = ((T.val : Int)+1,-(J.val : Int)))
    (large : 2*n ≤ w) (bits : w+7 ≤ W)
    (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (axis : Data W (m 32))
    (x : m 40 = ↑(132*2^n : Nat)) (y : m 41 = ↑(133*2^n : Nat))
    (modulus : Data W (m 46)) (base : m 49 = d)
    (stop : m 55 = ↑(q+2*zs.length : Nat)) (start : m (d-1) = q) (limit : m (d-6) = cap)
    (src : PayK.Header m q a M u ls.length w r D (mask F).val)
    (left : OrderK.Raw m (a+M) (ls.map fun l => (cellIndex l,0,(pay l : Int))))
    (tape : OrderK.PairsTape m q zs)
    (low : 135*2^n ≤ a) (sep : a+M+3*ls.length ≤ u) (past : u+2^n ≤ r)
    (room : r+2*ls.length+12*(ls.length+zs.length)+2*zs.length ≤ q-8)
    (endAt : q+2*zs.length ≤ d-6) (last : Addr H W d)
    (pos : 0 < M) (eq : D = (if final then M else 1)*G+(zs.map (costTag F opened pay)).sum)
    (fit : Data W (D : Int)) (dc : Data W (cap : Int)) :
    ∃ t l, l ≤ passCost n w ls.length zs.length + 44 ∧
      Eval H W (flush final) m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 27 = G ∧
      t 55 = ↑(if final then cap else q : Nat) ∧
      PayK.Header t q a M u ls.length w r G (mask F).val ∧
      (∀ j, QuotaK.retained j → j ≠ 55 → j ≠ q-7 →
        j < r+2*ls.length ∨ q-8 ≤ j → t j = m j) := by
  have pow := Nat.two_pow_pos n
  have lo : 135 ≤ q := by omega
  obtain ⟨v,reset,ptr,num,c,fr⟩ := PayK.reset_eval base zero one stop start limit lo endAt last dc
  have keep (j : Nat) (hj : QuotaK.retained j ∨ j = 2 ∨ j = 3) (ne : j ≠ 55) : v j = m j := by
    unfold QuotaK.retained at hj
    exact fr j (by omega) (by omega) (by omega) ne
  have header := src.transfer (t:=v) (by omega)
    (fun j hj _ => keep j (by unfold QuotaK.retained; omega) (by omega))
  have dw : Data W (w : Int) :=
    ShiftK.fit (p:=w) (by omega) (Nat.le_of_lt Nat.lt_two_pow_self)
  obtain ⟨v',load,addr,len,_,size,digits,labels,dense,field,_,_,two,save⟩ :=
    PayK.header_eval ptr ((keep _ (by decide) (by decide)).trans zero)
      ((keep _ (by decide) (by decide)).trans one)
      ((keep _ (by decide) (by decide)).trans x) ((keep _ (by decide) (by decide)).trans y)
      header (by omega) (last.down (by omega)) (last.down (by omega)).data
      (last.down (by omega)).data (last.down (by omega)).data (last.down (by omega)).data
      dw (last.down (by omega)).data fit (last.down (by have := (mask F).isLt; omega)).data
      (last.down (by omega)).data
  have same (j : Nat) (hj : QuotaK.retained j ∨ j = 2 ∨ j = 3) (ne : j ≠ 55) : v' j = m j :=
    (save j (by unfold QuotaK.retained at hj ⊢; omega)).trans (keep j hj ne)
  obtain ⟨v'',l,time,ev,z,o,ans,hold⟩ := worker_eval final s F opened pay ls zs
    keys positive bound cover valid large bits ((same _ (by decide) (by decide)).trans dim)
    ((same _ (by decide) (by decide)).trans zero) ((same _ (by decide) (by decide)).trans one)
    two addr len size digits (by rw [same _ (by decide) (by decide)]; exact axis)
    labels dense field ((save _ (by decide)).trans ptr) ((save _ (by decide)).trans num)
    ((same _ (by decide) (by decide)).trans x) ((same _ (by decide) (by decide)).trans y)
    (by rw [same _ (by decide) (by decide)]; exact modulus)
    (OrderK.raw_congr left (fun j hj _ => same j (by unfold QuotaK.retained; omega) (by omega)))
    (tape.congr (fun j hj _ => same j (by unfold QuotaK.retained; omega) (by omega)))
    (by omega) (by omega) room (last.down (by omega)) pos eq fit
  have stable (j : Nat) (hj : QuotaK.retained j) (ne : j ≠ 55)
      (off : j < r+2*ls.length ∨ q-8 ≤ j) :=
    (hold j hj off).trans (same j (.inl hj) ne)
  have data : Data W (G : Int) := by
    apply ScoreK.data_le fit
    have := Nat.le_mul_of_pos_left G (show 0 < (if final then M else 1) by split <;> omega)
    omega
  obtain ⟨t,done,z',o',out,cursor,head,frame⟩ := finish_eval final z o ans
    ((stable _ (by decide) (by decide) (by omega)).trans base)
    ((hold _ (by decide) (by omega)).trans ((save _ (by decide)).trans c))
    ((stable _ (by unfold QuotaK.retained; omega) (by omega) (by omega)).trans start)
    (src.transfer (by omega) (fun j hj _ => stable j (by unfold QuotaK.retained; omega)
      (by omega) (by omega))) lo (by omega) last data dc
  refine ⟨_,_,?_,reset.seq (load.seq (ev.seq done)),z',o',out,cursor,head,?_⟩
  · unfold passCost
    omega
  · intro j hj ne off away
    exact (frame j hj ne off).trans (stable j hj ne away)

end MSSC.RAM.Flow.ChunkK
