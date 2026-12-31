import MSSC.ChoosePerm
import MSSC.TallyOrder

/-! Count matches after gathering two arbitrarily ordered label lists.
Counting visits the sorted records without writing the matching pairs. -/
namespace MSSC.RAM.Flow.GatherK
open Covering.Join

variable {n B k H W Q a b c x y z : Nat} {m : Mem}
  {X Y Z : Table n} {g : Index n} {xs ys : List (Label n)}
  {D : Covering.MapSpec n} {u : Mask.Addr D.bits} {ts js : List (Index n)}

def tally := Cmd.seq gather OrderK.linearCount

def tallyCost (d N : Nat) := (d*40+59)*N + d*16+37

theorem tallyCost_le (d L R : Nat) :
    19*L+16*R+10 + OrderK.countSteps d (L+R) ≤ tallyCost d (L+R) := by
  rw [tallyCost,OrderK.countSteps,Nat.add_mul,Nat.mul_add d,← Nat.mul_assoc d]
  omega

theorem tally_eval (pos : 0 < Q) (ht : ts.Nodup) (hj : js.Nodup)
    (px : xs.Perm (leftGroup D u ts g.val)) (py : ys.Perm (rightGroup D u js g.val))
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (fits : Q ≤ 2^k) (bits : max (n+B+2+k) (2*(n+1))+4 ≤ W)
    (h : Tables m H W x y z g X Y Z)
    (src : Input m a b c xs ys) (room : Layout H W a b c xs.length ys.length)
    (off : Separate x y z (2^n) b (groupSize D u ts js g.val))
    (digits : m 32 = ↑(n+B+2+k : Nat)) (modulus : m 46 = Q)
    (last : Addr H W (b+OrderK.region g)) :
    ∃ t l, l ≤ tallyCost (n+B+2+k) (groupSize D u ts js g.val) ∧
      Eval H W tally m t l ∧ t 27 = ↑(groupCount D u Q X Y Z ts js g.val) ∧
      OrderK.Raw t b (outputRows g X Y Z xs ys) ∧ Preserves b (OrderK.region g) m t := by
  have size : xs.length+ys.length = groupSize D u ts js g.val :=
    by rw [px.length_eq,py.length_eq]; rfl
  obtain ⟨s,ev,len,read,keep⟩ := gather_eval h src room (size.symm ▸ off) hx hy hz (by omega)
  rw [size] at len keep
  have mid := room.mid
  have perm := outputRows_perm X Y Z px py
  have num : (outputRows g X Y Z xs ys).length = groupSize D u ts js g.val :=
    perm.length_eq.trans (groupRaw_size D u X Y Z ts js g.val)
  have cnt : OrderK.residualCount Q (outputRows g X Y Z xs ys) =
      groupCount D u Q X Y Z ts js g.val := by
    rw [← groupRaw_count,← OrderK.pairCount_convert pos,← OrderK.pairCount_convert pos]
    exact OrderK.pairCount_perm (perm.map _)
  have cap := OrderK.region_bound D u Q X Y Z ht hj g
  have small : OrderK.Small (n+B+2) (outputRows g X Y Z xs ys) :=
    fun e he => groupRaw_small D u X Y Z ts js g.val hx hy hz e (perm.mem_iff.mp he)
  have bound : (outputRows g X Y Z xs ys).length ≤ 2^(n+1) := by
    rw [num,Nat.pow_succ]
    exact Nat.le_trans (group_bounds D u ht hj g).2 (by have := Nat.two_pow_pos n; omega)
  obtain ⟨t,l,time,run,out,raw,save⟩ := OrderK.linearCount_eval_max pos
    ((keep 28 (by decide) (by omega)).trans src.base)
    (by rw [num]; exact len)
    ((keep 32 (by decide) (by omega)).trans digits)
    ((keep 46 (by decide) (by omega)).trans modulus) mid
    (last.down (by rw [num]; omega)) read small fits bound bits
  rw [num] at time save
  rw [cnt] at out
  refine ⟨_,_,?_,ev.seq run,out,raw,?_⟩
  · rw [← size] at time ⊢
    exact Nat.le_trans (Nat.add_le_add_left time _) (tallyCost_le _ _ _)
  · intro j hj away
    exact (save j hj.2 (by omega)).trans (keep j hj.1 (by omega))

end MSSC.RAM.Flow.GatherK
