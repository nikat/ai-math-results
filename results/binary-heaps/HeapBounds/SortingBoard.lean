import HeapBounds.SortingSeating
import HeapBounds.SortingAccounts

/-! A schedule is a finite function of the observed labels. The
sample used to exhibit consistency is chosen once for each possible
word of labels. All samples giving that word receive the same list
of paired positions. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Finset
open HeldSites.Calendar.Matching (frequency frequency_eq)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
set_option Elab.async false
variable {α : Type} [Fintype α] [LinearOrder α]



abbrev Duo (β : Type) := Kind × β × β

def Duo.map {β γ : Type} (f : β → γ) (z : Duo β) : Duo γ := (z.1,f z.2.1,f z.2.2)

def Duo.Allowed (test : α → Bool) (z : Duo (Tag α)) : Prop :=
  match z.1 with
  | .designated => z.2.1.1 = .left ∧ z.2.2.1 = .right ∧ test z.2.1.2 = true
  | .left => z.2.1.1 = .left ∧ z.2.2.1 = .left
  | .keep => z.2.1.1 = .keep ∧ z.2.2.1 = .keep
  | .free => True

def Duo.rate (g l w : α → α → ℝ) (z : Duo (Tag α)) : ℝ :=
  let i := z.2.1.2
  let j := z.2.2.2
  match z.1 with
  | .designated => g i j
  | .left => Plan.halfPrice l i j
  | .keep => Plan.halfPrice w i j
  | .free => 0

namespace Plan
variable {n : ℕ} (p : Plan α) (k : ℕ) (label : Fin n → Tag α) (test : α → Bool)

structure Board where
  witness : Sample k
  counts : p.Counts k witness label test
  place : (p.deck k witness).Slots × Bool ≃ Fin n
  marked : ∀ t b, label (place (.inl t,b)) = p.demand k witness (t,b)

variable {p k label test}
namespace Board
variable (a : p.Board k label test)

abbrev Tickets (a : p.Board k label test) := (p.deck k a.witness).Slots

def entry (t : a.Tickets) : Duo (Fin n) :=
  (p.kind k a.witness t,a.place (t,true),a.place (t,false))

def pairs := List.ofFn fun i => a.entry ((Fintype.equivFin a.Tickets).symm i)

theorem picked (i j : α) (pos : 0 < matrix false p.first p.second i j k a.witness) :
    test i = true := by
  have h := a.counts.use i
  by_contra q
  rw [ite_eq_right q] at h
  have z := p.left_budget i k a.witness
  rw [← h] at z
  simp [matrix,cell,portion,Nat.eq_zero_of_le_zero z] at pos

theorem valid (t : a.Tickets) :
    Duo.Allowed test (Duo.map label (a.entry t)) := by
  rcases t with ⟨⟨b,i,j⟩,h⟩|t
  · simp only [entry,Duo.map,a.marked,Duo.Allowed,kind,demand]
    cases b
    · simp only [Bool.false_eq_true,ite_false,ite_true]
      split_ifs <;> exact ⟨rfl,rfl⟩
    · exact ⟨rfl,rfl,a.picked i j (lt_of_le_of_lt (Nat.zero_le _) h.isLt)⟩
  · trivial

theorem marked_price (g l w : α → α → ℝ) (t : (p.deck k a.witness).Main) :
    Duo.rate g l w (Duo.map label (a.entry (.inl t))) = p.quote k a.witness g l w t := by
  simp only [entry,Duo.map,a.marked,Duo.rate,kind,demand,quote,↓reduceIte,Bool.false_eq_true]
  split_ifs <;> rfl

theorem invoice (g l w : α → α → ℝ) :
    ((a.pairs.map (fun z => 32 * Duo.rate g l w (Duo.map label z))).sum / (2:ℝ)^k) =
    p.predicted g l w k a.witness := by
  rw [pairs,List.map_ofFn,HeldVisit.Physical.sum_table]
  simp only [Function.comp_apply]
  rw [(Fintype.equivFin a.Tickets).symm.sum_comp
    (fun t => 32 * Duo.rate g l w (Duo.map label (a.entry t)))]
  rw [Fintype.sum_sum_type]
  have free (t) : Duo.rate g l w (Duo.map label (a.entry (.inr t))) = 0 := rfl
  simp only [free,a.marked_price,mul_zero,sum_const_zero,add_zero]
  exact p.invoice k a.witness _ _ _

end Board
end Plan
end
end HeapBounds.Inventory.Pairing
