import MSSC.FlowScaled
import MSSC.FlowPowers
import MSSC.FlowPointers
import MSSC.FlowShift

/-! Compute both scaled tables on the RAM without writing to the
minimum tape, the input tables or the bit counters. -/
namespace MSSC.RAM.Flow.Scale
open Refine Pack

def route := Cmd.seq powers (.seq pointers shift)
def routeBound (n β : Nat) := 18*2^n+4*n+8*β+21

theorem route_eval {n β k H W : Nat} {f g : Table n} {m : Mem}
    (curr : Current β k f g m) (hf : Bounded β f) (hg : Bounded β g)
    (hk : k ≤ β) (high : 256*2^n ≤ H) (bits : n+4*β+14 ≤ W) :
    ∃ t l, l ≤ routeBound n β ∧ Eval H W route m t l ∧ Scaled β k f g t := by
  have last := last_addr n high (W:=W) (by omega)
  have room := base_room n
  obtain ⟨s,l,cost,pow,z,_,bias,divisor,save⟩ := powers_eval curr.arrays.bits curr.left
    (last.down (by omega)) (by omega)
  have current : Current β k f g s := preserve curr (fun j hj => save j (by omega))
  obtain ⟨u,init,o,num,src,dst,keep⟩ := pointers_eval current.arrays.size high (W:=W) (by omega)
  have cu : Current β k f g u := preserve current (fun j hj => keep j (by omega))
  obtain ⟨t,ev,cells,same⟩ := shift_eval ((keep 2 (by omega)).trans z) o num src dst
    ((keep 11 (by omega)).trans bias) ((keep 12 (by omega)).trans divisor)
    (by omega) (Nat.le_refl _) last (input_data cu.arrays hf hg hk (by omega))
  refine ⟨_,_,by unfold routeBound; omega,pow.seq (init.seq ev),?_⟩
  apply scaled_of_shift _ cu.arrays hf hg hk cells
  exact preserve cu (fun j hj => same j (by omega) (by unfold start at hj; omega))

end MSSC.RAM.Flow.Scale
