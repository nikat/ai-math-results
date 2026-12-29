import HeapBounds.SortingSeats
import HeapBounds.SortingSelect

/-! Count unordered pairs using one triangle, halving the diagonal.
The incidence identity holds at every row, including at small sample
sizes and for empty classes. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

namespace Candidates

variable {α : Type} [Fintype α] [LinearOrder α] (a : Candidates α) (k : ℕ) (s : Sample k)

def strictPair (i j : α) :=
  if i < j then matrix true a.rest a.rest i j k s
  else if i = j then matrix true a.rest a.rest i i k s / 2
  else 0

theorem ordinary_total (i j : α) :
    a.strictPair k s i j + a.strictPair k s j i = matrix true a.rest a.rest i j k s := by
  rcases lt_trichotomy i j with h | h | h
  · simp [strictPair,h,h.not_gt,h.ne']
  · subst j
    simp [strictPair,diagonal]
    omega
  · simp [strictPair,h,h.not_gt,h.ne',symmetric a.rest j i]

def deck : Deck α where
  quota b i j := if b then matrix false a.first a.second i j k s else a.strictPair k s i j
  spare i := unused false a.first a.second i k s +
    unused false a.second a.first i k s + unused true a.rest a.rest i k s

theorem incidence (i : α) : (a.deck k s).need i = a.population i k s := by
  have eq : total a.first = total a.second := a.first_total.trans a.second_total.symm
  simp only [Deck.need,Fintype.sum_bool,deck,↓reduceIte,Bool.false_eq_true,a.ordinary_total]
  rw [sum_add_distrib]
  rw [sum_congr (s₁:=univ) (s₂:=univ) (f:=fun j => matrix false a.first a.second j i k s)
    rfl (fun j _ => congrFun (congrFun (transpose _ _ eq j i) k) s)]
  change row false a.first a.second i k s + row false a.second a.first i k s +
    row true a.rest a.rest i k s + _ = _
  have x := (row_budget false _ _ eq i k s).1
  have y := (row_budget false _ _ eq.symm i k s).1
  have z := (row_budget true a.rest a.rest rfl i k s).1
  have b := a.used i k s
  have m : a.rest i k s = a.population i k s - a.first i k s - a.second i k s := rfl
  unfold unused
  omega

theorem fits {ι : Type} [Fintype ι] (rows : ι → α)
    (h : ∀ i, Fintype.card {x // rows x = i} = a.population i k s) :
    (a.deck k s).Fits rows := fun i => (h i).trans (a.incidence k s i).symm

theorem guarded (i j : α) (h : 0 < (a.deck k s).quota true i j) :
    a.left i = true ∧ a.right j = true := by
  change 0 < matrix false a.first a.second i j k s at h
  have x := take_le (p:=a.pairs) (A:=a.L) (fun _ _ => min_le_left _ _) i k s
  have y := take_le (p:=a.pairs) (A:=a.R) (fun _ _ => min_le_right _ _) j k s
  change a.first i k s ≤ (if a.left i then _ else 0) at x
  change a.second j k s ≤ (if a.right j then _ else 0) at y
  constructor
  · by_contra t
    rw [ite_eq_right t] at x
    simp [matrix,cell,portion,Nat.eq_zero_of_le_zero x] at h
  · by_contra t
    rw [ite_eq_right t] at y
    simp [matrix,cell,portion,Nat.eq_zero_of_le_zero y] at h

end Candidates

end
end HeapBounds.Inventory.Lower.Sorting
