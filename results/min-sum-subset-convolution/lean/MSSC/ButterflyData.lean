import MSSC.ButterflyLayout
import MSSC.ButterflyLevels
import MSSC.KronWidth

namespace MSSC.RAM.Flow.Butterfly
open Suffix

theorem Holds.zip_data {lo hi n w v u W : Nat} {m : Mem} {x y : Cube n} {b : Bin}
    (hx : Holds m hi x) (hy : Holds m lo y)
    (sx : Small w x) (sy : Small v y) (sz : Small u (Cube.zip b.apply x y))
    (a : w+2 ≤ W) (c : v+2 ≤ W) (d : u+2 ≤ W) (i : Nat) (lt : i < 2^n) :
    Data W (m (hi+i)) ∧ Data W (m (lo+i)) ∧ Data W (b.apply (m (hi+i)) (m (lo+i))) := by
  obtain ⟨j,rfl⟩ := offset_surj lt
  have bound := sz j
  rw [Cube.atMask_zip] at bound
  rw [hx j,hy j]
  exact ⟨Nat.le_trans (Kron.width_of_pow (sx j)) a,
    Nat.le_trans (Kron.width_of_pow (sy j)) c,Nat.le_trans (Kron.width_of_pow bound) d⟩

end MSSC.RAM.Flow.Butterfly
