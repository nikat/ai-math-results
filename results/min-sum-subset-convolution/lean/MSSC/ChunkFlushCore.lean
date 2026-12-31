import MSSC.ChunkMove

/-! The per-block worker has read-only access to both the payment template
and the buffered reports. Its sorting space lies between the two. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK

variable {n H W a M r q w D G : Nat} {m : Mem}
    (final : Bool) (s : Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (pay : Join.Label n → Nat) (ls : List (Join.Label n)) (zs : List OrderK.Report)

def worker := Cmd.seq (move final)
  (.seq StageK.copy (.seq rebase (.seq toTags settle)))

theorem worker_eval (keys : ls.Perm ((s.cellKeys F).filter opened))
    (positive : ∀ l, 0 < pay l) (bound : ∀ l, pay l ≤ 2^w)
    (cover : ∀ z ∈ zs, tagLabel F z ∈ s.cellKeys F)
    (valid : ∀ z ∈ zs, ∃ T J : Index n, z = ((T.val : Int)+1,-(J.val : Int)))
    (large : 2*n ≤ w) (bits : w+7 ≤ W)
    (dim : m 0 = n) (zero : m 2 = 0) (one : m 3 = 1) (two : m 10 = 2)
    (start : m 24 = a) (len : m 25 = M) (size : m 30 = ls.length)
    (digits : m 31 = w) (axis : Data W (m 32)) (labels : m 34 = r)
    (dense : m 35 = D) (field : m 37 = (mask F).val) (src : m 38 = q)
    (rem : m 39 = zs.length) (x : m 40 = ↑(132*2^n : Nat)) (y : m 41 = ↑(133*2^n : Nat))
    (modulus : Data W (m 46))
    (left : OrderK.Raw m (a+M) (ls.map fun l => (cellIndex l,0,(pay l : Int))))
    (tape : OrderK.PairsTape m q zs)
    (low : 80 ≤ a) (sep : a+M+3*ls.length+2^n ≤ r)
    (room : r+2*ls.length+12*(ls.length+zs.length)+2*zs.length ≤ q-8)
    (last : Addr H W (q+2*zs.length))
    (pos : 0 < M) (eq : D = (if final then M else 1)*G+(zs.map (costTag F opened pay)).sum)
    (fit : Data W (D : Int)) :
    ∃ t l, l ≤ 21*ls.length+12+settleTime n w ls.length zs.length ∧
      Eval H W (worker final) m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 27 = G ∧
      (∀ j, QuotaK.retained j → j < r+2*ls.length ∨ q-8 ≤ j → t j = m j) := by
  let b := r+2*ls.length
  have lower : 80 ≤ b := by unfold b; omega
  have upper : b+12*(ls.length+zs.length)+2*zs.length ≤ q-8 := room
  obtain ⟨u,go,read,count,out,base,ker,stay⟩ := move_eval final zero one start len size labels
    low (by omega) (last.down (by omega))
  have stable (j : Nat) (hj : j < 11 ∨ j ≥ 80) :=
    stay j (by unfold StageK.copySafe; omega) (by omega) (by omega)
  obtain ⟨v,copy,stop,raw,fr⟩ := copy_eval pay ls
    ((stable _ (by decide)).trans zero) ((stable _ (by decide)).trans one) read count out
    (OrderK.raw_congr left (fun j hj _ => stable _ (by omega))) large (by omega)
    (fun l _ => bound l) (by omega) (by omega) (last.down (by omega))
  have keep (j : Nat) (hj : StageK.copySafe j) (ne : j ≠ 33 ∧ j ≠ 36)
      (off : j < b ∨ q-8 ≤ j) : v j = m j :=
    (fr j hj (by omega)).trans (stay j hj ne.1 ne.2)
  have lowAt (j : Nat) (hj : j < 11 ∨ 36 < j ∧ j < 80) :=
    keep j (by unfold StageK.copySafe; omega) (by omega) (by omega)
  obtain ⟨u',changeBase,dst,radix,save⟩ := rebase_eval
    ((lowAt _ (by decide)).trans zero) stop
    ((lowAt _ (by decide)).trans x) ((lowAt _ (by decide)).trans y)
    (by omega) (by omega) (last.down (by omega))
  have reg (j : Nat) (hj : j < 11 ∨ 36 < j ∧ j < 80) :=
    (save j (by omega) (by omega)).trans (lowAt j hj)
  obtain ⟨v',tag,maskVal,ptr,num,hld⟩ := toTags_eval
    (last.down (by omega)) ((reg _ (by decide)).trans zero)
    ((reg _ (by decide)).trans field) ((reg _ (by decide)).trans src)
    ((reg _ (by decide)).trans rem)
    (last.down (by have := (mask F).isLt; omega)).data
    (last.down (by omega)).data (last.down (by omega)).data
  have pass (j : Nat) (hj : j < 4 ∨ j = 10 ∨ 30 ≤ j) :=
    (hld j (by omega)).trans (save j (by omega) (by omega))
  have small (j : Nat) (hj : j < 4 ∨ j = 10 ∨ 30 ≤ j ∧ j ≤ 32 ∨ j = 35 ∨ j = 46) :=
    (pass j (by omega)).trans
      (keep j (by unfold StageK.copySafe; omega) (by omega) (by omega))
  have retained (j : Nat) (hj : QuotaK.retained j) (off : j < b ∨ q-8 ≤ j) : v' j = m j := by
    unfold QuotaK.retained at hj
    exact (hld j (by omega)).trans ((save j (by omega) (by omega)).trans
      (keep j (by unfold StageK.copySafe; omega) (by omega) off))
  obtain ⟨ks,perm,active⟩ := extend_keys s F opened keys
  obtain ⟨t,l,time,run,z,o,ans,same⟩ := settle_eval F opened pay ks zs
    (fun l _ => positive l) (perm.nodup_iff.mpr (s.cellKeys_nodup F))
    (fun z hz => perm.mem_iff.mpr (cover z hz)) (fun l _ => bound l)
    large bits (congrArg List.length active) ((small _ (by decide)).trans dim)
    ((small _ (by decide)).trans zero) ((small _ (by decide)).trans one)
    ((small _ (by decide)).trans two) maskVal ptr num
    ((hld _ (by decide)).trans radix) ((hld _ (by decide)).trans dst)
    ((pass 33 (by decide)).trans ((fr _ (by decide) (by omega)).trans base))
    ((small _ (by decide)).trans size) ((small _ (by decide)).trans digits)
    (by rw [small 32 (by decide)]; exact axis) (by rw [small 46 (by decide)]; exact modulus)
    ((small _ (by decide)).trans dense)
    ((pass 36 (by decide)).trans ((fr _ (by decide) (by omega)).trans ker))
    (by split <;> omega)
    (by rw [active]; exact OrderK.raw_congr raw (fun j hj _ => pass j (by omega)))
    (tape.congr (fun j hj _ => retained j (by unfold QuotaK.retained; omega) (by omega)))
    valid lower (by omega) last (last.down (by omega)) eq fit
  refine ⟨_,_,?_,go.seq (copy.seq (changeBase.seq (tag.seq run))),z,o,ans,?_⟩
  · omega
  · intro j hj off
    exact (same j hj (by omega)).trans (retained j hj off)

end MSSC.RAM.Flow.ChunkK
