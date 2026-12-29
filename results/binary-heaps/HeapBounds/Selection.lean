import HeapBounds.Sequential
import HeapBounds.Retention

/-! # Upper inventory changes from local slot counts

Use a finite mixture on each history. The mixture weights include
the mass of the history and may depend on the observed comparisons.
An empty mixture covers inactive histories. -/
namespace HeapBounds.Inventory.Selection
open Regroup Shuffle Finset Guard.Retention Guard.Local
open Lower.ThirtyOne.Score
noncomputable section

inductive Test where
  | below
  | highest
  | twice

def rate (k : ℕ) : Test → ℝ
  | .below => 2*((k:ℝ)+1)/(2*(k+1)+1)
  | .highest => 1/(2*((k:ℝ)+1)+1)
  | .twice => 2*((k:ℝ)+1)/(2*(k+1)+1) * ((k : ℝ)/(k+1))

structure Trial (k : ℕ) where
  s : Side
  fresh : ℕ
  A : Finset Guard.Local.Order
  B : Finset Guard.Local.Order
  a : Family s true k A
  b : Family s false (k+1) B
  na : A.Nonempty
  nb : B.Nonempty
  free : ∀ z ∈ pool A B, fresh ∉ z

def Trial.observed {k : ℕ} (z : Trial k) : Test → ℝ
  | .below => average (pool z.A z.B)
      (fun w => ((weaves [z.fresh] w).card : ℝ)) / (2*((k:ℝ)+1)+1)
  | .highest => average (pool z.A z.B) (fun _ => 1) / (2*((k:ℝ)+1)+1)
  | .twice => fraction (k+1) z.s z.fresh z.A z.B

theorem Trial.observed_eq {k : ℕ} (z : Trial k) (e : Test) :
    z.observed e = rate k e := by
  have pos : 0 < ((pool z.A z.B).card : ℝ) := by
    rw [card_pool z.a z.b]
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (card_pos.mpr z.na) (card_pos.mpr z.nb))
      (Nat.choose_pos (Nat.le_add_right _ _))
  have constant (f : Guard.Local.Order → ℝ) (a : ℝ)
      (hf : ∀ w ∈ pool z.A z.B, f w = a) : average (pool z.A z.B) f = a := by
    rw [average, sum_congr rfl hf,sum_const,nsmul_eq_mul,mul_div_cancel_left₀ _ pos.ne']
  cases e with
  | twice => exact two_losses z.a z.b z.na z.nb z.free
  | highest =>
    rw [Trial.observed,constant _ 1 (fun _ _ => rfl)]
    rfl
  | below =>
    rw [Trial.observed,constant _ (2*((k:ℝ)+1))]
    · rfl
    intro w hw
    exact_mod_cast Nat.succ.inj (slots z.a z.b hw (z.free w hw))

/-- The two totals refer to the same observations, trial orders
and multiplicities. -/
structure Totals (k : ℕ) (e : Test) (success available : ℝ) where
  size : ℕ
  trial : Fin size → Trial k
  amount : Fin size → ℝ
  nonneg : ∀ i, 0 ≤ amount i
  all : available = ∑ i, amount i
  hits : success = ∑ i, amount i * (trial i).observed e

theorem Totals.eq {k : ℕ} {e : Test} {s a : ℝ} (t : Totals k e s a) :
    s = rate k e * a := by
  obtain ⟨n,z,r,_,ha,hs⟩ := t
  rw [ha,hs,mul_sum]
  exact sum_congr rfl fun i _ => by rw [Trial.observed_eq,mul_comm]

structure Batch (m : ℕ) (e : Test) (Y X : Count) where
  H : (k : ℕ) → Fin (2^k) → Type
  obs : ∀ k i, Sample k → H k i
  success : ∀ k, Fin (2^k) → Sample k → ℝ
  available : ∀ k, Fin (2^k) → Sample k → ℝ
  totals : ∀ k i h, Totals m e
    (Regroup.expect (onHistory (fun _ => 1) (obs k i) h) (success k i))
    (Regroup.expect (onHistory (fun _ => 1) (obs k i) h) (available k i))
  seen : ∀ k (i j : Fin (2^k)), i < j → ∃ f : H k j → ℝ,
    ∀ s, success k i s - rate m e * available k i s = f (obs k j s)
  bound : ℝ
  bounded : ∀ k i s, |success k i s - rate m e * available k i s| ≤ bound
  round : ℝ
  counted : ∀ k s, Y k s = Stream.tally success k s
  budget : ∀ k s, |Stream.tally available k s - X k s| ≤ round / (2:ℝ)^k

namespace Batch
variable {m : ℕ} {e : Test} {Y X : Count} (b : Batch m e Y X)

def stream : Stream where
  H := b.H
  history := b.obs
  paid := b.success
  price k i s := rate m e * b.available k i s
  localLaw := by
    intro k i h
    rw [(b.totals k i h).eq]
    unfold Regroup.expect
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  previous := b.seen
  bound := b.bound
  bounded := b.bounded

def update : Update Y (fun k s => rate m e * X k s) := by
  apply b.stream.update 0 (|rate m e| * b.round)
  · exact Filter.Eventually.of_forall fun k s => by
      rw [b.counted]; simp [stream]
  · refine Filter.Eventually.of_forall fun k s => ?_
    have h := mul_le_mul_of_nonneg_left (b.budget k s) (abs_nonneg (rate m e))
    simpa only [Stream.tally,stream,← mul_sum,mul_div_assoc,← mul_sub,abs_mul] using h

end Batch

def Batch.atRate {m : ℕ} {e : Test} {Y X : Count} (b : Batch m e Y X)
    {r : ℝ} (h : rate m e = r) : Update Y (fun k s => r * X k s) := by
  rw [← h]
  exact b.update

/-- For a successful right-hand selection the highest slot is used.
The second level is inspected only for the two continuing pools. -/
structure Batches (P : Pools) where
  l7 : Batch 62 .below P.left7 (fun k s => P.X k s - P.take6 k s + P.Z k s)
  r7 : Batch 62 .highest P.right7 P.pool5
  l8 : Batch 126 .below P.left8 (fun k s => P.left7 k s - P.take7 k s)
  r8 : Batch 126 .highest P.right8 P.pool6
  step6 : Batch 62 .twice P.pool6 P.pool5
  step7 : Batch 126 .twice P.pool7 P.pool6

def Batches.steps {P : Pools} (a : Batches P)
    (hx : Adjusted P.X lowScore) (hy : Adjusted P.Y Lower.ThirtyOne.Probe.highPool)
    (hz : Adjusted P.Z nine) (ht : Adjusted P.T Lower.ThirtyOne.Probe.freePool) :
    Steps P :=
  ⟨hx,hy,hz,ht,
    a.l7.atRate (by norm_num [rate]),a.r7.atRate (by norm_num [rate]),
    a.l8.atRate (by norm_num [rate]),a.r8.atRate (by norm_num [rate]),
    a.step6.atRate (by norm_num [rate]),a.step7.atRate (by norm_num [rate])⟩

end
end HeapBounds.Inventory.Selection
#print axioms HeapBounds.Inventory.Selection.Trial.observed_eq
#print axioms HeapBounds.Inventory.Selection.Batch.update
#print axioms HeapBounds.Inventory.Selection.Batches.steps

