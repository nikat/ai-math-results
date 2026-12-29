import HeapBounds.SortingDemand

/-! Allocate requests of each role to distinct physical copies.
Only the classification of the common left pool into candidate and
additional labels is needed to reconstruct the two cuts. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Finset
open HeldSites.Calendar.Matching (frequency frequency_eq)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000
set_option Elab.async false
variable {α : Type} [Fintype α] [LinearOrder α]


namespace Plan
variable (p : Plan α) (k : ℕ) (s : Sample k)
variable {ι : Type} [Fintype ι] (label : ι → Tag α) (test : α → Bool)

structure Counts : Prop where
  all : ∃ labels : ι → α, ∀ i, Fintype.card {j // labels j = i} = p.population i k s
  left : ∀ i, frequency label (.left,i) = p.left i k s + p.extra i k s
  right : ∀ i, frequency label (.right,i) = p.right i k s
  keep : ∀ i, frequency label (.keep,i) = p.keep i k s
  use : ∀ i, (if test i then frequency label (.left,i) else 0) = p.left i k s

variable {p k s label test}
theorem Counts.enough (h : p.Counts k s label test) (z : Tag α) :
    frequency (p.demand k s) z ≤ frequency label z := by
  conv_lhs => unfold frequency
  rw [count_by_role p k s (fun i => if i = z then 1 else 0)]
  rcases z with ⟨r,i⟩
  cases r with
  | left =>
    simp [h.left]
    have b := (row_budget false _ _ p.balanced i k s).1
    have c := (row_budget true p.active p.active rfl i k s).1
    have d := p.left_budget i k s
    unfold active at c ⊢
    omega
  | right =>
    rw [h.right]
    simpa using (row_budget false _ _ p.balanced.symm i k s).1.trans
      (p.right_budget i k s)
  | keep => rw [h.keep]; simpa using (row_budget true p.keep p.keep rfl i k s).1
  | retired => simp


theorem Counts.arrange (h : p.Counts k s label test) (he : Even (Fintype.card ι)) :
    ∃ e : ((p.deck k s).Slots × Bool) ≃ ι, ∀ t b,
      label (e (.inl t,b)) = p.demand k s (t,b) :=
  HeldSites.Calendar.Matching.fill (p.demand k s) label
    (Fintype.card_congr (p.slots k s (Classical.choose h.all) (Classical.choose_spec h.all) he)) h.enough

theorem Counts.same {t : Sample k} (h : p.Counts k s label test) (q : p.Counts k t label test)
    (g l w : α → α → ℝ) : p.predicted g l w k s = p.predicted g l w k t := by
  have a (i) := (h.use i).symm.trans (q.use i)
  have b (i) := (h.right i).symm.trans (q.right i)
  have c (i) := (h.keep i).symm.trans (q.keep i)
  have d (i) : p.extra i k s = p.extra i k t :=
    Nat.add_left_cancel ((congrArg (· + p.extra i k s) (a i).symm).trans
      ((h.left i).symm.trans (q.left i)))
  simp only [predicted,charge,norm,matrix,total,first,second,active,take,used,a,b,c,d]

end Plan
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Plan.Counts.arrange
