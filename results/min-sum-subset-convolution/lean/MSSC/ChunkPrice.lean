import MSSC.ChunkRun

/-! All blocks and all splits share one allowance for the number of
actual reports. The two table passes are charged to the scan. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ExactFilter

variable {n i t B V : Nat} (p : Part n) (β k : Nat) (f g h : Table n)
    (ps : List (Part n))

def trialTime (i V digits : Nat) :=
  2 + cost (p.stage i) digits p.keys.length (p.hits β k f g h i V)

def budget (i digits t B : Nat) :=
  13*scanCosts ps i digits + (207*n+96*t+268)*(keyCount ps+B+ps.length) + 9

private theorem charge (digits : Nat) (small : (p.maps i).bits ≤ t) :
    StageK.cost p i + trialTime p β k f g h i V digits + 7 ≤
      13*ShiftK.scanCost (p.stage i) digits +
      (207*n+96*t+268)*(p.keys.length+p.hits β k f g h i V+1) := by
  have width : (p.stage i).D.bits ≤ t := small
  have kernel := PayK.kernel_charge (p.stage i) digits
  have table := StageK.table_charge p i digits
  let fee := rate n (2*n+(p.stage i).D.bits)+44
  have keys := Nat.mul_le_mul_right p.keys.length
    (show fee+31 ≤ 207*n+96*t+268 by unfold fee rate; omega)
  have hits := Nat.mul_le_mul_right (p.hits β k f g h i V)
    (show 20+fee ≤ 207*n+96*t+268 by unfold fee rate; omega)
  have extra : fee+35 ≤ 207*n+96*t+268 := by unfold fee rate; omega
  rw [Nat.add_mul fee 31] at keys
  unfold StageK.cost trialTime cost
  rw [prepareTime_eq,CellSumK.prepareCost,PayKernelK.buildCost,PayKernelK.cost,
    show (15*n+12)*2^(p.stage i).D.bits+5+5 =
      (15*n+12)*2^(p.stage i).D.bits+10 by omega,
    finishCost, Nat.mul_succ (207*n+96*t+268), Nat.mul_add (207*n+96*t+268)]
  dsimp only
  rw [Nat.mul_succ (rate n (2*n+(p.stage i).D.bits)+44)]
  unfold fee at keys hits extra
  omega

private theorem sum_charge (digits : Nat) (small : ∀ p ∈ ps, (p.maps i).bits ≤ t) :
    (ps.map fun p => StageK.cost p i).sum +
    (ps.map fun p => trialTime p β k f g h i V digits).sum + 7*ps.length ≤
      13*scanCosts ps i digits + (207*n+96*t+268)*
        (keyCount ps + (ps.map fun p => p.hits β k f g h i V).sum + ps.length) := by
  unfold scanCosts keyCount
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have head := charge p β k f g h (V:=V) digits (small p List.mem_cons_self)
    have tail := ih (fun q hq => small q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    simp only [Nat.mul_add (207*n+96*t+268),Nat.mul_one] at head tail ⊢
    omega

theorem budget_le (digits : Nat) (small : ∀ p ∈ ps, (p.maps i).bits ≤ t)
    (hits : count V (pool β k f g h ps i) ≤ B) :
    (ps.map fun p => StageK.cost p i).sum +
    (ps.map fun p => trialTime p β k f g h i V digits).sum + 7*ps.length + 9 ≤
      budget ps i digits t B := by
  rw [count_pool] at hits
  exact Nat.add_le_add_right (Nat.le_trans (sum_charge β k f g h ps digits small)
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add_left hits _) _)) _)) _

theorem trialTime_le (digits : Nat) (small : ∀ p ∈ ps, (p.maps i).bits ≤ t)
    (hits : count V (pool β k f g h ps i) ≤ B) :
    (ps.map fun p => trialTime p β k f g h i V digits).sum ≤
      13*scanCosts ps i digits + (207*n+96*t+268)*(keyCount ps+B+ps.length) := by
  have h := budget_le β k f g h ps digits small hits
  unfold budget at h
  omega

theorem jobs_le (digits : Nat) (small : ∀ p ∈ ps, (p.maps i).bits ≤ t)
    (hits : count V (pool β k f g h ps i) ≤ B) :
    (ps.map fun p => StageK.cost p i + trialTime p β k f g h i V digits).sum +
      7*ps.length + 9 ≤ budget ps i digits t B := by
  refine Nat.le_trans ?_ (budget_le β k f g h ps digits small hits)
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  clear small hits
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

end MSSC.RAM.Flow.ChunkK
