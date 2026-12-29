import HeapBounds.RoutedWords
import HeapBounds.RoutedSchedule

/-! A fixed-word version of the eight bill reductions. The observed
counts may refer to the physical states of the schedule. -/
namespace HeapBounds.Inventory.Routed
open Truncation Truncation.Routing Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option Elab.async false


open Boundary Pricing
open scoped Classical
set_option linter.concreteInstances false

attribute [local instance] c5 c6 c7 states starts

def ordinaryWord (x : layer5.S) := (ordinary (Dist.point x)).total
def firstWord (x : thirtyOne.Pair) := (start (Dist.point x)).diff

structure StartTests (a b : ℕ → ℝ) where
  base : layer5.S → Inventory.Count
  switched : thirtyOne.Pair → Inventory.Count
  after : Observed base law63 (1/64) ordinaryWord
  chosen : Observed switched first5 scale5 firstWord
  baseline : ∀ᶠ K in atTop, a K = fixed (K-1) + bill base plain K
  first : ∀ᶠ K in atTop, b K = bill switched change K

theorem StartTests.enough {a b : ℕ → ℝ} (u : StartTests a b) : Nonempty (Initial a b) := by
  obtain ⟨B,hB,eB⟩ := u.after.table 5
  obtain ⟨C,hC,eC⟩ := u.chosen.table 5
  change ∀ K, bill B plain K = bill u.base plain K at eB
  change ∀ K, bill C change K = bill u.switched change K at eC
  refine ⟨⟨B,C,hB,hC,?_,?_⟩⟩
  · filter_upwards [u.baseline] with K hK
    rw [hK,eB]
  · filter_upwards [u.first] with K hK
    rw [hK,eC]

def test {n v c p k : ℕ} (a : Level n v c p) (ne : IsEmpty a.Pending)
    (hv : v+2+1 ≤ visitBound k) (hc : ((c+c+p:ℕ):ℝ) ≤ finishBound k)
    (phase : Guard.Phase) (x : a.Pair) :=
  (a.switchAt ne hv hc (Dist.point x) phase).diff

def word6 := test (k:=6) layer5 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
def word7 := test (k:=7) layer6 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
def word8 := test (k:=8) layer7 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])


structure UpperTests (L : ℕ → Ledger) where
  g6 : Joint layer5.Known
  g7 : Joint layer6.Known
  g8 : Joint layer7.Known
  j6 : Joint layer5.Known
  j7 : Joint layer6.Known
  j8 : Joint layer7.Known
  mg6 : Observed g6 guard6 (y/128) (word6 .formation)
  mg7 : Observed g7 guard7 (q7/256) (word7 .formation)
  mg8 : Observed g8 guard8 (q8/512) (word8 .formation)
  mj6 : Observed j6 first6 (scale6*accept6) (word6 .firstVisit)
  mj7 : Observed j7 first7 scale7 (word7 .firstVisit)
  mj8 : Observed j8 first8 scale8 (word8 .firstVisit)
  fg6 : ∀ᶠ k in atTop, (L k).g6 = bill g6 (at6 .formation) k
  fg7 : ∀ᶠ k in atTop, (L k).g7 = bill g7 (at7 .formation) k
  fg8 : ∀ᶠ k in atTop, (L k).g8 = bill g8 (at8 .formation) k
  fj6 : ∀ᶠ k in atTop, (L k).a6 = bill j6 (at6 .firstVisit) k
  fj7 : ∀ᶠ k in atTop, (L k).a7 = bill j7 (at7 .firstVisit) k
  fj8 : ∀ᶠ k in atTop, (L k).a8 = bill j8 (at8 .firstVisit) k


theorem UpperTests.enough {L : ℕ → Ledger} (u : UpperTests L) : Nonempty (Changes L) := by
  obtain ⟨bg6,hg6,eg6⟩ := u.mg6.table 6
  change ∀ K, bill bg6 (at6 .formation) K = bill u.g6 (at6 .formation) K at eg6
  obtain ⟨bg7,hg7,eg7⟩ := u.mg7.table 7
  change ∀ K, bill bg7 (at7 .formation) K = bill u.g7 (at7 .formation) K at eg7
  obtain ⟨bg8,hg8,eg8⟩ := u.mg8.table 8
  change ∀ K, bill bg8 (at8 .formation) K = bill u.g8 (at8 .formation) K at eg8
  obtain ⟨bj6,hj6,ej6⟩ := u.mj6.table 6
  change ∀ K, bill bj6 (at6 .firstVisit) K = bill u.j6 (at6 .firstVisit) K at ej6
  obtain ⟨bj7,hj7,ej7⟩ := u.mj7.table 7
  change ∀ K, bill bj7 (at7 .firstVisit) K = bill u.j7 (at7 .firstVisit) K at ej7
  obtain ⟨bj8,hj8,ej8⟩ := u.mj8.table 8
  change ∀ K, bill bj8 (at8 .firstVisit) K = bill u.j8 (at8 .firstVisit) K at ej8
  refine ⟨⟨bg6,bg7,bg8,bj6,bj7,bj8,
    hg6.marginals,hg7.marginals,hg8.marginals,hj6.marginals,hj7.marginals,hj8.marginals,?_,?_,?_,?_,?_,?_⟩⟩
  · filter_upwards [u.fg6] with K hK
    rw [hK,eg6]
  · filter_upwards [u.fg7] with K hK
    rw [hK,eg7]
  · filter_upwards [u.fg8] with K hK
    rw [hK,eg8]
  · filter_upwards [u.fj6] with K hK
    rw [hK,ej6]
  · filter_upwards [u.fj7] with K hK
    rw [hK,ej7]
  · filter_upwards [u.fj8] with K hK
    rw [hK,ej8]


end
end HeapBounds.Inventory.Routed


#print axioms HeapBounds.Inventory.Routed.StartTests.enough
#print axioms HeapBounds.Inventory.Routed.UpperTests.enough
