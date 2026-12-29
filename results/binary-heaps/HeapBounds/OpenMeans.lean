import HeapBounds.OpenReads
import HeapBounds.AdaptiveHigh

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem win_mass (m k : ℕ) :
    win m k * total = mass (W m k) one := by
  simpa [win,one] using product (W m k) one total_pos

theorem lose_mass (m : ℕ) :
    lose m * total = mass one (W m 0) := by
  simpa [lose,one] using product one (W m 0) total_pos

theorem win_front (m k : ℕ) :
    win (m+1) k = win 1 k + m * (A 2-A 1) := by
  have e (t : thirtyOne.Pair) :
      W (m+1) k t.1 = W 1 k t.1 + m * (run 2 t.1 - run 1 t.1) := W_front m k _
  rw [win,funext e,Dist.add,Dist.mul,Dist.sub]
  rfl

theorem lose_front (m : ℕ) :
    lose (m+1) = lose 1 + m * (B 2-B 1) := by
  have e (t : thirtyOne.Pair) :
      W (m+1) 0 t.2 = W 1 0 t.2 + m * (run 2 t.2 - run 1 t.2) := W_front m 0 _
  rw [lose,funext e,Dist.add,Dist.mul,Dist.sub]
  rfl

theorem win_tail (m k : ℕ) :
    win m (k+1) = win m 1 + k * (win m 2 - win m 1) := by
  have e (t : thirtyOne.Pair) :
      W m (k+1) t.1 = W m 1 t.1 + k * (W m 2 t.1 - W m 1 t.1) := W_tail m k _
  rw [win,funext e,Dist.add,Dist.mul,Dist.sub]
  rfl

theorem riseA' (k m : ℕ) : A (k+1+m) = A 1 + (k+m:ℕ)*(A 2-A 1) := by
  rw [Nat.add_right_comm,riseA]

theorem riseB' (k m : ℕ) : B (k+1+m) = B 1 + (k+m:ℕ)*(B 2-B 1) := by
  rw [Nat.add_right_comm,riseB]

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
