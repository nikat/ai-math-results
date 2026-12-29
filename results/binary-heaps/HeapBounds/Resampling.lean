import HeapBounds.LocalAverage
import HeapBounds.LocalOrder
import HeapBounds.Allocation

/-!
# The reduction to a single fifteen-key experiment

The balance hypothesis is unconditional on fifteen labels. A multiplier
depending on the two selected kinds can be absorbed into the test. The
local averaging lemma then handles every external observation left
unchanged by resampling.
-/
namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven Finset
noncomputable section

def markPair (q : Ranks 15) :=
  (kind (localBlock q left7),kind (localBlock q right7))

def Balance : Prop := ∀ f : Test, ∑ q, localTest f q = ∑ q, localTest (resample f) q

def times (h : ℕ × ℕ → ℝ) (f : Test) : Test :=
  fun a b p => f a b p * h (a.index,b.index)

theorem times_resample (h : ℕ × ℕ → ℝ) (f : Test) :
    resample (times h f) = times h (resample f) := by
  funext a b p
  simp only [resample,trial,times,direction,climb_law]
  split_ifs <;> ring

theorem weighted (law : Balance) (f : Test) (W : Ranks 15 → ℝ)
    (stable : ∀ x y, markPair x = markPair y → W x = W y) :
    ∑ q, (localTest f q - localTest (resample f) q) * W q = 0 := by
  classical
  let h := fun p : ℕ × ℕ =>
    if hp : ∃ q, markPair q = p then W hp.choose else 0
  have eq (q : Ranks 15) : W q = h (markPair q) := by
    have hx : ∃ r, markPair r = markPair q := ⟨q,rfl⟩
    dsimp only [h]
    rw [dite_eq_left hx]
    exact stable _ _ hx.choose_spec.symm
  simp_rw [eq,sub_mul]
  rw [sum_sub_distrib,sub_eq_zero]
  have b := law (times h f)
  rw [times_resample] at b
  exact b

theorem singleSite_of_balance (law : Balance) : SingleSite := by
  intro k i a b hi ha hb ne f W hw
  let e := sites hi ha hb ne
  have z : ∑ s, (localTest f (compress e s) -
      localTest (resample f) (compress e s)) * W s = 0 := by
    apply local_average e markPair (fun q => localTest f q - localTest (resample f) q)
      (weighted law f)
    intro s t same kinds
    apply hw
    refine ⟨fun j hj ji => free_outside same hj (fun eq => ji (Fin.ext eq)),
      fun c _ ca cb => seven_outside same ca cb,?_,?_⟩
    · rw [sites_left_kind s hi ha hb ne,sites_left_kind t hi ha hb ne]
      exact congrArg Prod.fst kinds
    · rw [sites_right_kind s hi ha hb ne,sites_right_kind t hi ha hb ne]
      exact congrArg Prod.snd kinds
  have eq (s : Sample k) (g : Test) : localRead i a b g s = localTest g (compress e s) :=
    sites_test s hi ha hb ne g
  simp only [← eq,sub_mul,sum_sub_distrib,sub_eq_zero] at z
  exact z

theorem fresh_of_balance (law : Balance) : Fresh rows :=
  fresh_of_singleSite (singleSite_of_balance law)

def readyOfBalance (law : Balance) : Ready := completeReady (fresh_of_balance law)

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation

#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.fresh_of_balance
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.readyOfBalance
