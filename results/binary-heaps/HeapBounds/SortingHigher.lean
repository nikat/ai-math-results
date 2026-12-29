import HeapBounds.SortingArrange

/-! From the second pass on, the whole live left pool is eligible.
Count the copies of each role in the observed list, including the
retired positions in the total length only. -/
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

variable {β : Type} {k n : ℕ} {s : Sample k} {p : Plan α} {test : α → Bool}
  {xs : List β} {tag : β → Tag α} {labs : Fin n → Tag α}

theorem of_index (h : p.Counts k s labs test) (e : xs.length = n)
    (eq : ∀ i, tag (xs.get i) = labs (Fin.cast e i)) : p.Ready k s tag test xs := by
  subst n
  rw [← show (fun i => tag (xs.get i)) = labs from funext eq] at h
  exact h

theorem of_map {ys : List (Tag α)} (h : p.Counts k s ys.get test) (eq : xs.map tag = ys) :
    p.Ready k s tag test xs := by
  subst ys
  apply of_index h (by simp)
  intro i
  simp

def copies (ls : List (Tag α)) (r : Role) (i : α) := frequency ls.get (r,i)
def supply (ls : List (Tag α)) (i : α) := Fintype.card {j // (ls.get j).2 = i}

omit [Fintype α] in
theorem enough_copies (ls : List (Tag α)) (i : α) :
    copies ls .left i + copies ls .right i + 0 + copies ls .keep i ≤ supply ls i := by
  simp only [copies,supply,frequency,← frequency_eq,Nat.add_zero,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  by_cases h : (ls.get x).2 = i
  · rw [ite_eq_left h]
    split_ifs <;> first | omega | simp_all
  · simp [Prod.ext_iff] at h ⊢
    simp [h]

variable (labels : ∀ h, Sample h → List (Tag α))
    (bound : ∀ h t, (labels h t).length ≤ 2^h/32)

def higher : Plan α where
  population i k s := supply (labels k s) i
  left i k s := copies (labels k s) .left i
  right i k s := copies (labels k s) .right i
  keep i k s := copies (labels k s) .keep i
  extra _ _ _ := 0
  capacity i k s := enough_copies _ _
  bound k s := by
    unfold total supply
    rw [← Fintype.card_sigma,
        Fintype.card_congr (Equiv.sigmaFiberEquiv (fun i => ((labels k s).get i).2)),
        Fintype.card_fin]
    exact bound k s

theorem higher_counts (k : ℕ) (s : Sample k) :
    (higher labels bound).Counts k s (labels k s).get (fun _ => true) :=
  ⟨⟨fun i => ((labels k s).get i).2, fun _ => rfl⟩, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, fun _ => rfl⟩

theorem higher_ready (eq : xs.map tag = labels k s) :
    (higher labels bound).Ready k s tag (fun _ => true) xs :=
  of_map (higher_counts labels bound k s) eq

end Plan
end
end HeapBounds.Inventory.Pairing

#print axioms HeapBounds.Inventory.Pairing.Plan.higher_ready
