import HeapBounds.SortingQuota

/-! Three pools of pairs at an adaptive layer. Use product quotas
within each active pool. Overflow from any class is merged ordinarily
and cannot be selected again. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option Elab.async false

variable {α : Type} [Fintype α] [LinearOrder α]


structure Plan (α : Type) [Fintype α] where
  population : Batch α
  left : Batch α
  right : Batch α
  extra : Batch α
  keep : Batch α
  capacity : ∀ i k s, left i k s + right i k s + extra i k s + keep i k s ≤ population i k s
  bound : ∀ k s, total population k s ≤ 2^k/32

namespace Plan
variable (p : Plan α)
def used : Lower.Raw := fun k s => min (total p.left k s) (total p.right k s)
def first := take p.used p.left
def second := take p.used p.right
def active : Batch α := fun i k s => p.left i k s - p.first i k s + p.extra i k s

theorem left_budget (i k s) : p.first i k s ≤ p.left i k s :=
  take_le (p:=p.used) (A:=p.left) (fun _ _ => min_le_left _ _) i k s

theorem right_budget (i k s) : p.second i k s ≤ p.right i k s :=
  take_le (p:=p.used) (A:=p.right) (fun _ _ => min_le_right _ _) i k s

theorem partition (i k s) :
    p.first i k s + p.second i k s + p.active i k s + p.keep i k s ≤ p.population i k s := by
  have := p.capacity i k s
  have := p.left_budget i k s
  have := p.right_budget i k s
  unfold active
  omega

theorem size_first : total p.first = p.used := total_take (fun _ _ => min_le_left _ _)
theorem size_second : total p.second = p.used := total_take (fun _ _ => min_le_right _ _)

theorem bounds (k s) :
    p.used k s ≤ 2^k/32 ∧ total p.active k s ≤ 2^k/32 ∧ total p.keep k s ≤ 2^k/32 := by
  have h := le_trans (sum_le_sum (s:=univ) fun i _ => p.partition i k s) (p.bound k s)
  simp only [sum_add_distrib] at h
  change total p.first k s + total p.second k s +
    total p.active k s + total p.keep k s ≤ _ at h
  rw [p.size_first] at h
  omega

variable (k : ℕ) (s : Sample k)
def half (A : Batch α) (i j : α) :=
  if i < j then matrix true A A i j k s else
  if i = j then matrix true A A i i k s / 2 else 0

theorem reflect (A : Batch α) (i j : α) :
    half k s A i j + half k s A j i = matrix true A A i j k s := by
  rcases lt_trichotomy i j with h | h | h
  · simp [half,h,h.not_gt,h.ne']
  · subst j
    simp [half,diagonal]
    omega
  · simp [half,h,h.not_gt,h.ne',symmetric A j i]

def busy (i : α) :=
  row false p.first p.second i k s + row false p.second p.first i k s +
    row true p.active p.active i k s + row true p.keep p.keep i k s

theorem balanced : total p.first = total p.second := p.size_first.trans p.size_second.symm

theorem busy_bound (i : α) : p.busy k s i ≤ p.population i k s :=
  (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (row_budget false _ _ p.balanced i k s).1
    (row_budget false _ _ p.balanced.symm i k s).1) (row_budget true _ _ rfl i k s).1)
      (row_budget true _ _ rfl i k s).1).trans (p.partition i k s)

def deck : Deck α where
  quota b i j := if b then matrix false p.first p.second i j k s
    else half k s p.active i j + half k s p.keep i j
  spare i := p.population i k s - p.busy k s i

theorem census (i : α) : (p.deck k s).need i = p.population i k s := by
  have e (j : α) := congrFun (congrFun (transpose _ _ p.balanced j i) k) s
  have a (j : α) :
      half k s p.active i j + half k s p.keep i j +
      (half k s p.active j i + half k s p.keep j i) =
      matrix true p.active p.active i j k s + matrix true p.keep p.keep i j k s := by
    rw [add_add_add_comm,reflect,reflect]
  simp only [Deck.need,Fintype.sum_bool,deck,↓reduceIte,Bool.false_eq_true,a]
  simp only [sum_add_distrib]
  rw [sum_congr (s₁:=univ) rfl (fun j _ => e j)]
  have t := p.busy_bound k s i
  unfold busy row at t ⊢
  omega

def slots {ι : Type} [Fintype ι] (labels : ι → α)
    (h : ∀ i, Fintype.card {x // labels x = i} = p.population i k s)
    (he : Even (Fintype.card ι)) : (p.deck k s).Slots × Bool ≃ ι :=
  (p.deck k s).arrange labels (fun i => (h i).trans (p.census k s i).symm) he

end Plan

end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Plan.slots
