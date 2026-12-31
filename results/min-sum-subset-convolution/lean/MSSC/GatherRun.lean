import MSSC.GatherBoth
import MSSC.JoinCore

/-! At a fixed structural key, the two label lists suffice for
the raw stream. The caller supplies three signed tables. -/
namespace MSSC.RAM.Flow.GatherK
open Covering.Join

variable {n B k H W Q a b c x y z r N L : Nat} {m t : Mem}
  {X Y Z : Table n} {g : Index n} {side : Bool} {xs ys : List (Label n)}

variable {D : Covering.MapSpec n} {u : Mask.Addr D.bits} {ts js : List (Index n)}

theorem group_rows (D : Covering.MapSpec n) (u : Mask.Addr D.bits)
    (X Y Z : Table n) (ts js : List (Index n)) (g : Index n) :
    outputRows g X Y Z (leftGroup D u ts g.val) (rightGroup D u js g.val) =
      groupRaw D u X Y Z ts js g.val := by
  unfold outputRows groupRaw taggedRows OrderK.tagged
  refine congr (congrArg List.append ?_) ?_
  · apply List.map_congr_left
    intro i hi
    have eq : leftKey D u i.1 i.2 = g.val := (mem_atKey.mp hi).2
    simp only [record,eq,ite_true]
  · apply List.map_congr_left
    intro i hi
    have eq : rightKey D u i.1 i.2 = g.val := (mem_atKey.mp hi).2
    simp [record,eq]

def command := Cmd.seq gather OrderK.linear

def workload (d L R C : Nat) := OrderK.workSteps d (L+R) C + 19*L+16*R+10

def free (j : Nat) := safe j ∧ OrderK.protectedReg j

def Preserves (b N : Nat) (m t : Mem) :=
  ∀ j, free j → j < b ∨ b+N ≤ j → t j = m j

theorem command_eval (pos : 0 < Q) (ht : ts.Nodup) (hj : js.Nodup)
    (hx : ∀ i, (X i).natAbs ≤ 2^B) (hy : ∀ i, (Y i).natAbs ≤ 2^B)
    (hz : ∀ i, (Z i).natAbs ≤ 2^B) (fits : Q ≤ 2^k) (bits : n+B+2+k+4 ≤ W)
    (h : Tables m H W x y z g X Y Z)
    (src : Input m a b c (leftGroup D u ts g.val) (rightGroup D u js g.val))
    (room : Layout H W a b c (leftGroup D u ts g.val).length (rightGroup D u js g.val).length)
    (off : Separate x y z (2^n) b (groupSize D u ts js g.val))
    (digits : m 32 = ↑(n+B+2+k : Nat)) (modulus : m 46 = Q)
    (last : Addr H W (b+OrderK.region g)) :
    ∃ t l, l ≤ workload (n+B+2+k) (leftGroup D u ts g.val).length (rightGroup D u js g.val).length
        (groupCount D u Q X Y Z ts js g.val) ∧
      Eval H W command m t l ∧
      t 34 = ↑(b+12*groupSize D u ts js g.val+2*groupCount D u Q X Y Z ts js g.val : Nat) ∧
      OrderK.PairsTape t (b+12*groupSize D u ts js g.val)
        (OrderK.taggedOutput D u pos X Y Z ts js (n+B+2+k) g.val) ∧
      OrderK.Raw t b (groupRaw D u X Y Z ts js g.val) ∧ Preserves b (OrderK.region g) m t := by
  obtain ⟨s,ev,len,read,keep⟩ := gather_eval h src room off hx hy hz (by omega)
  rw [group_rows] at read
  have mid := room.mid
  obtain ⟨t,l,time,run,out,tape,raw,save⟩ := OrderK.group_eval pos ht hj hx hy hz fits bits
    ((keep 28 (by decide) (by omega)).trans src.base) len
    ((keep 32 (by decide) (by omega)).trans digits)
    ((keep 46 (by decide) (by omega)).trans modulus) mid last read
  refine ⟨_,_,?_,ev.seq run,out,tape,raw,?_⟩
  · unfold workload OrderK.workSteps
    change l ≤ OrderK.workSteps (n+B+2+k)
      ((leftGroup D u ts g.val).length+(rightGroup D u js g.val).length)
      (groupCount D u Q X Y Z ts js g.val) at time
    unfold OrderK.workSteps at time
    omega
  · have cap := OrderK.region_bound D u Q X Y Z ht hj g
    intro j hj away
    apply (save j hj.2 (by omega)).trans
    unfold groupSize at cap
    exact keep j hj.1 (by omega)

end MSSC.RAM.Flow.GatherK
