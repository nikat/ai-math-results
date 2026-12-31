import MSSC.PayReader

/-! Time and space of one correction stage. The table of kernel sizes
takes at most one quarter of the counting budget even if there are no reports. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier CellSumK

variable {n : Nat} (s : Plan n) (p L C : Nat)

def reportTime := 2*ShiftK.scanCost s p + 20*C

def correctionTime := reportTime s p C + prepareCost n (2^s.D.bits) L +
  settleTime n (2*n+s.D.bits) L C

theorem kernel_charge :
    4 * (((15*n+12)*2^s.D.bits+10)*2^n) ≤ ShiftK.scanCost s p := by
  let M := 2^s.D.bits
  let K := ShapeK.keyPrice s.B.length n+10
  have grow : 10 ≤ 10*M := Nat.le_mul_of_pos_right 10 (Nat.two_pow_pos _)
  have per : 4*((15*n+12)*M+10) ≤ K*M := by
    calc
      _ ≤ (4*((15*n+12)+10))*M := by rw [Nat.mul_assoc 4 _ M, Nat.add_mul (15*n+12) 10 M]; omega
      _ ≤ K*M := Nat.mul_le_mul_right M (by unfold K ShapeK.keyPrice; omega)
  calc
    _ = (4*((15*n+12)*M+10))*2^n := (Nat.mul_assoc ..).symm
    _ ≤ K*M*2^n := Nat.mul_le_mul_right (2^n) per
    _ = M*(2^n*K) := by ac_rfl
    _ ≤ M*(2^n*K+26) := Nat.mul_le_mul_left M (Nat.le_add_right ..)
    _ ≤ ShiftK.scanCost s p := by unfold ShiftK.scanCost M K; omega

theorem overhead_eq (n M w L C : Nat) :
    20*C + prepareCost n M L + settleTime n w L C =
      ((15*n+12)*M+10)*2^n + (40*w+58)*L + (40*w+15*n+99)*C + 16*w + 57 := by
  unfold prepareCost PayKernelK.buildCost PayKernelK.cost settleTime adjustTime matchTime
    OrderK.workSteps
  rw [show (15*n+12)*M+5+5 = (15*n+12)*M+10 by omega,
    Nat.mul_add w, ← Nat.mul_assoc w, Nat.mul_comm w 40, Nat.mul_comm w 16,
    Nat.mul_add (40*w),Nat.add_mul (15*n) 22,Nat.add_mul (40*w) 58,
    Nat.add_mul (40*w+15*n) 99, Nat.add_mul (40*w) (15*n)]
  omega

theorem correctionTime_scaled :
    4*correctionTime s p L C ≤ 9*ShiftK.scanCost s p +
      4*((40*(2*n+s.D.bits)+58)*L + (40*(2*n+s.D.bits)+15*n+99)*C +
        16*(2*n+s.D.bits) + 57) := by
  have := overhead_eq n (2^s.D.bits) (2*n+s.D.bits) L C
  have := kernel_charge s p
  unfold correctionTime reportTime
  omega

theorem correctionTime_le :
    correctionTime s p L C ≤ 3*ShiftK.scanCost s p + (95*n+40*s.D.bits+99)*(L+C+1) := by
  have h := correctionTime_scaled s p L C
  have left := Nat.mul_le_mul_right L (show 40*(2*n+s.D.bits)+58 ≤ 95*n+40*s.D.bits+99 by omega)
  have right := Nat.mul_le_mul_right C
    (show 40*(2*n+s.D.bits)+15*n+99 ≤ 95*n+40*s.D.bits+99 by omega)
  rw [Nat.mul_add _ (L+C), Nat.mul_one,Nat.mul_add _ L C]
  omega

def payWeights (a M L : Nat) := a+M+3*L
def payLabels (n a M L : Nat) := payWeights a M L+2^n
def payTags (n a M L C : Nat) := payLabels n a M L+2*L+3*C
def payLimit (n a M L C : Nat) := a+M+2^n+12*L+14*C

theorem payPeak_le (n a M L C : Nat) :
    max (payTags n a M L C+2*C) (a+12*(L+C)+2*C) ≤ payLimit n a M L C := by
  have := Nat.two_pow_pos n
  unfold payTags payLabels payWeights payLimit
  omega

theorem payLayout {n a M L C H W last : Nat}
    (fit : Addr H W (payLimit n a M L C)) (room : payLimit n a M L C ≤ last) :
    let u := payWeights a M L
    let r := payLabels n a M L
    let q := payTags n a M L C
    a+M ≤ u ∧ a+3*L ≤ u ∧ u+2^n ≤ r ∧ r+2*L ≤ q ∧ a+3*(L+C) ≤ q ∧
    Addr H W (q+2*C) ∧ Addr H W (a+12*(L+C)+2*C) ∧
    r ≤ last ∧ a+12*(L+C)+2*C ≤ last := by
  have := Nat.two_pow_pos n
  have peak := payPeak_le n a M L C
  dsimp only [payTags, payLabels, payWeights] at *
  refine ⟨by omega,by omega,by omega,by omega,by omega,fit.down (by omega),
    fit.down (by omega),by omega,by omega⟩

end MSSC.RAM.Flow.PayK
