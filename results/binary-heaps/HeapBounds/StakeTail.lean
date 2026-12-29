import HeapBounds.StakeTable
import HeapBounds.FrequencyFold

namespace HeapBounds.Truncation.Concrete.Stake
open Boundary
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def D := seed * 32 * 311
def filter (q : Slot) (k : ℕ) (y : thirtyOne.S) :=
  if Count.cutoff k y then payoff q y else 0

theorem units_ok (x : thirtyOne.S) : (units x:ℝ) = 32 * (Count.share x).val := by
  cases h : right31 x <;> cases e : left31 x <;>
    norm_num [units,Count.share,h,e,Count.ratio_val]

theorem deposit_ok {x : thirtyOne.S} {n : ℕ} {t : Table} (q : Slot) (k : ℕ)
    (h : deposit x n = some t) :
    Table.val q k t = n * (32 * ((Count.share x).val * filter q k x)) := by
  by_cases e : right31 x = true
  · simp [deposit,e] at h
    subst t
    simp [Count.share,e,Table.val,Table.get]
  have f : right31 x = false := by simpa using e
  simp [deposit,f] at h
  obtain ⟨v,h,rfl⟩ := h
  rw [Table.val,Table.fromAt_get]
  have c : (10-score31 x ≤ k) ↔ (9 < k+score31 x) := by omega
  simp only [c,filter,Count.cutoff,f,Bool.not_false,Bool.true_and,decide_eq_true_eq]
  split
  · rw [batch_ok h,Nat.cast_mul,units_ok]
    ring
  · simp

def Correct (t : Table) : Prop := ∀ q k, k ≤ 10 →
  Table.val q k t * 315 = D * residual.eval (filter q k)

theorem build_ok {t : Table} (h : build = some t) : Correct t := by
  intro q k _
  have e := all31.ok (Table.val q k)
    (fun x => 32 * ((Count.share x).val * filter q k x))
    (Table.val_add q k) (fun _ _ _ p => deposit_ok q k p) h
  rw [e,Dist.mul,Count.residual_law,D]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Stake
