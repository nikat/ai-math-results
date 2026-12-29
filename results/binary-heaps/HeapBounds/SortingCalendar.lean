import HeapBounds.SortingRoute

/-! Every occupied physical row is used exactly once by the next
pass. The guard branch is enabled only on the prescribed classes. -/
namespace HeapBounds.HeldSites.Calendar.Series
open HeapBounds.Inventory HeapBounds.Inventory.Lower HeapBounds.Inventory.Lower.Sorting
open HeapBounds.Inventory.Lower.Sorting.Parents HeapBounds.Inventory.Lower.Sorting.Parents.Tickets
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Boundary
open Filter Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

variable [LinearOrder State] (p : Series) (k : ℕ) (s : Sample k)

theorem route_used {i : ℕ} {r : Link (Fin (2^k))} (m : p.route k s i = some r) (b : Bool) :
    r.2 b ∈ p.used k s := active _ _ _ (p.routed k s) m b

theorem route_injective {i j : ℕ} {r u : Link (Fin (2^k))}
    (m : p.route k s i = some r) (n : p.route k s j = some u) {b c : Bool}
    (q : r.2 b = u.2 c) : i = j ∧ b = c :=
  Tickets.unique _ _ _ (p.routed k s) m n q

theorem route_guard {i : ℕ} {r : Link (Fin (2^k))} (m : p.route k s i = some r) (b : r.1 = true) :
    left31 (p.rawAt k s (r.2 true)) = true ∧ right31 (p.rawAt k s (r.2 false)) = true := by
  obtain ⟨e,t,_,rfl⟩ := Tickets.read _ _ _ (p.routed k s) m
  rw [HeldVisit.Storage.left_test (normalized _),HeldVisit.Storage.right_test (normalized _)]
  exact p.parents.guarded_slot k s _ (p.routed k s) e t b

theorem route_size (he : Even (Fintype.card (p.used k s))) :
    Fintype.card (p.parents.lot k s).Slots * 2 = (p.used k s).card :=
  ((p.parents.lot k s).size _ (p.routed k s) he).trans (Fintype.card_coe _)

theorem route_bound (he : Even (Fintype.card (p.used k s))) :
    Fintype.card (p.parents.lot k s).Slots ≤ 2^k := by
  have := p.route_size k s he
  have := p.used_bound k s
  omega

theorem route_onto (he : Even (Fintype.card (p.used k s))) (x : p.used k s) :
    ∃ i : Fin (2^k), ∃ r b, p.route k s i = some r ∧ r.2 b = x.val := by
  obtain ⟨i,r,b,q,e,w⟩ := Tickets.complete _ _ _ (p.routed k s) he x
  exact ⟨⟨i,lt_of_lt_of_le q (p.route_bound k s he)⟩,r,b,e,w⟩

def costAt63 (f : Join.Input → ℝ) (j : Fin (2^k)) :=
  cost f (p.rawAt k s) (p.route k s j)

def cleanUp (f : Join.Input → ℝ) (j : ℕ) : ℝ :=
  if h : Even (Fintype.card (p.used k s)) then
    endPrice _ _ (p.routed k s) h f j
  else 0

theorem cleanUp_bound {f : Join.Input → ℝ} {B : ℝ} (hb : 0 ≤ B) (u : ∀ t, |f t| ≤ B)
    (j : ℕ) : |p.cleanUp k s f j| ≤ 2*B := by
  unfold cleanUp
  split
  · exact end_small _ _ _ _ hb u j
  · rw [abs_zero]
    positivity

theorem route_invoice (he : Even (Fintype.card (p.used k s))) {f : Join.Input → ℝ}
    (hf : Stable f) :
    (∑ i, p.costAt63 k s f i) / (2:ℝ)^k =
      p.parents.principal f k s + p.parents.leftover (fun l t => p.cleanUp l t f) k s := by
  have a (i : Fin (2^k)) :
      p.costAt63 k s f i = cost f (p.nameAt k s) (p.route k s i) := by
    unfold costAt63
    cases p.route k s i <;> simp only [cost,nameAt,rate_eq hf]
  simp only [a,route]
  rw [invoice _ _ _ (p.routed k s) he f (p.route_bound k s he),p.parents.full_bill]
  simp only [leftover,cleanUp,dite_eq_left he]

end
end HeapBounds.HeldSites.Calendar.Series

#print axioms HeapBounds.HeldSites.Calendar.Series.route_invoice
#print axioms HeapBounds.HeldSites.Calendar.Series.route_onto
#print axioms HeapBounds.HeldSites.Calendar.Series.route_known
