import HeapBounds.Replacement

namespace HeapBounds.Inventory
open Filter Finset
noncomputable section

private theorem split_charge {n : ℕ} (f : Fin (n+1) → ℝ) :
    (∑ i, f i) = f 0 + ∑ j : Fin n, f j.succ := by
  have e : (univ : Finset (Fin (n+1))) = insert 0 (univ.image Fin.succ) := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  have h : (0 : Fin (n+1)) ∉ univ.image Fin.succ := by simp
  have inj : Function.Injective (Fin.succ : Fin n → Fin (n+1)) := by
    intro a b he
    simpa using he
  rw [e,sum_insert h,sum_image inj.injOn]

/-- Insert one forecast population with a constant price. The pool and
its price are unchanged, and the new term enters both accounting sums. -/
def Mix.withCharge {a b : ℕ → ℝ} {pool : Count} {mass x : ℝ} {X : Count}
    (m : Mix a b pool mass) (f : Forecast X x) (c : ℝ) :
    Mix (fun k => a k + avg (X k) * c) (fun k => b k + x*c) pool mass where
  classes := m.classes + 1
  freq := Fin.cases X m.freq
  weight := Fin.cases x m.weight
  predicted := by
    intro i
    cases i using Fin.cases with
    | zero => exact f
    | succ j => exact m.predicted j
  common := m.common
  main := m.main
  price := Fin.cases (fun _ => c) m.price
  cap := max m.cap |c|
  single k := (m.single k).trans (le_max_left _ _)
  bounded := by
    intro i k
    cases i using Fin.cases with
    | zero => exact le_max_right _ _
    | succ j => exact (m.bounded j k).trans (le_max_left _ _)
  finite := by
    filter_upwards [m.finite] with k hk
    rw [hk,split_charge]
    simp only [Fin.cases_zero,Fin.cases_succ]
    ring
  fixed := by
    filter_upwards [m.fixed] with k hk
    rw [hk,split_charge]
    simp only [Fin.cases_zero,Fin.cases_succ]
    ring

end
end HeapBounds.Inventory

#print axioms HeapBounds.Inventory.Mix.withCharge
