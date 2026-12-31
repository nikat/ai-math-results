import MSSC.EmitLinear
import MSSC.JoinGroupTags
import MSSC.JoinBatch

/-! Charge a single structural key. The writable interval includes
all raw records and the complete matched output of this group. -/
namespace MSSC.RAM.Flow.OrderK
open Covering Covering.Join

variable {n B k H W Q a : Nat} {m : Mem}
  {ts js : List (Index n)} {X Y Z : Table n}
  {D : MapSpec n} {u : Mask.Addr D.bits} {g : Index n}

def region (g : Index n) := 14*2^(n-Join.pop (bitsOf g))+12

theorem region_le (g : Index n) : region g ≤ 14*2^n+12 :=
  Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (Nat.sub_le n _))) _

theorem region_bound (D : MapSpec n) (u : Mask.Addr D.bits) (Q : Nat) (X Y Z : Table n)
    (ht : ts.Nodup) (hj : js.Nodup) (g : Index n) :
    12*groupSize D u ts js g.val + 2*groupCount D u Q X Y Z ts js g.val ≤ region g := by
  have size := group_sum D u ht hj g
  have count := groupCount_bound D u Q X Y Z ht hj g
  unfold region groupSize
  omega

def taggedOutput (D : MapSpec n) (u : Mask.Addr D.bits) (pos : 0 < Q) (X Y Z : Table n)
    (ts js : List (Index n)) (d g : Nat) :=
  reports (sortedRows pos (groupRaw D u X Y Z ts js g) d)

theorem group_eval (pos : 0 < Q) (ht : ts.Nodup) (hj : js.Nodup)
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (fits : Q ≤ 2^k) (bits : n+B+2+k+4 ≤ W)
    (src : m 28 = a) (size : m 30 = groupSize D u ts js g.val)
    (digits : m 32 = ↑(n+B+2+k : Nat)) (modulus : m 46 = Q)
    (lo : 80 ≤ a) (last : Addr H W (a+region g))
    (read : Raw m a (groupRaw D u X Y Z ts js g.val)) :
    ∃ t l, l ≤ groupWork D u Q X Y Z ts js (n+B+2+k) 26 9 g.val ∧
      Eval H W linear m t l ∧
      t 34 = ↑(a+12*groupSize D u ts js g.val+2*groupCount D u Q X Y Z ts js g.val : Nat) ∧
      PairsTape t (a+12*groupSize D u ts js g.val) (taggedOutput D u pos X Y Z ts js (n+B+2+k) g.val) ∧
      Raw t a (groupRaw D u X Y Z ts js g.val) ∧
      Limits a (groupSize D u ts js g.val) (groupCount D u Q X Y Z ts js g.val) m t := by
  have len : (groupRaw D u X Y Z ts js g.val).length = groupSize D u ts js g.val :=
    groupRaw_size D u X Y Z ts js g.val
  have eq := groupRaw_count D u X Y Z ts js g.val Q
  have room := region_bound D u Q X Y Z ht hj g
  obtain ⟨t,l,time,ev,out,tape,raw,save⟩ := linear_eval pos src (by rw [len]; exact size)
    digits modulus lo (last.down (by rw [len,eq]; omega)) read
    (groupRaw_small D u X Y Z ts js g.val hx hy hz) fits bits
    (groupRaw_signed D u X Y Z ts js g.val pos)
    (groupRaw_fit D u X Y Z ts js g.val pos _ (by omega))
  rw [len,eq] at time out save
  rw [len] at tape
  exact ⟨_,_,time,ev,out,tape,raw,save⟩

end MSSC.RAM.Flow.OrderK
