import HeapBounds.Supply
import HeapBounds.Regroup

/-!
# Turning sequential comparison histories into population updates

We may expose additional comparisons before selecting the next pair.
Each earlier error has to be readable from the later history. Cross
moments are then zero by the local conditional price identity.
-/
namespace HeapBounds.Inventory
open Regroup Finset Filter
noncomputable section

/-- The two real values may include a fixed normalizing factor, such
as 128 for one output per eventual group of 127 keys. Use zeros at
inactive slots. -/
structure Stream where
  H : (k : ℕ) → Fin (2^k) → Type
  history : ∀ k i, Sample k → H k i
  paid : ∀ k, Fin (2^k) → Sample k → ℝ
  price : ∀ k, Fin (2^k) → Sample k → ℝ
  localLaw : ∀ k i, Cond (fun _ => 1) (history k i) (paid k i) (price k i)
  previous : ∀ k (i j : Fin (2^k)), i < j →
    ∃ f : H k j → ℝ, ∀ s, paid k i s - price k i s = f (history k j s)
  bound : ℝ
  bounded : ∀ k i s, |paid k i s - price k i s| ≤ bound

namespace Stream

variable (D : Stream)

def diff (k : ℕ) (i : Fin (2^k)) (s : Sample k) := D.paid k i s - D.price k i s

theorem ordered (k : ℕ) (i j : Fin (2^k)) (h : i < j) :
    avg (fun s => D.diff k j s * D.diff k i s) = 0 := by
  obtain ⟨f,hf⟩ := D.previous k i j h
  have e := ((D.localLaw k j).history_mul f).expect_eq
  simp only [Regroup.expect,one_mul] at e
  simp only [avg,diff,hf,sub_mul,sum_sub_distrib,e,sub_self,zero_div]

theorem orthogonal (k : ℕ) (i j : Fin (2^k)) (h : i ≠ j) :
    avg (fun s => D.diff k i s * D.diff k j s) = 0 := by
  rcases lt_or_gt_of_ne h with h|h
  · simp_rw [mul_comm (D.diff k i _)]
    exact D.ordered k i j h
  · exact D.ordered k j i h

def noise : Noise where
  term := D.diff
  bound := D.bound
  bounded := D.bounded
  centered k i := by
    have e := (D.localLaw k i).expect_eq
    simp only [Regroup.expect,one_mul] at e
    simp only [avg,diff,sum_sub_distrib,e,sub_self,zero_div]
  off k i j h := (D.orthogonal k i j h).le

def tally (X : ∀ k, Fin (2^k) → Sample k → ℝ) : Count :=
  fun k s => (∑ i, X k i s) / (2:ℝ)^k

theorem value (k : ℕ) (s : Sample k) :
    D.noise.value k s = tally D.paid k s - tally D.price k s := by
  simp only [noise,Noise.value,diff,tally,sum_sub_distrib,sub_div]

def update {X Y : Count} (a b : ℝ)
    (realized : ∀ᶠ k in atTop, ∀ s, |Y k s - tally D.paid k s| ≤ a / (2:ℝ)^k)
    (predicted : ∀ᶠ k in atTop, ∀ s, |tally D.price k s - X k s| ≤ b / (2:ℝ)^k) :
    Update Y X where
  noise := D.noise
  round := a+b
  budget := by
    filter_upwards [realized,predicted] with k hy hx
    intro s
    rw [D.value,show Y k s - (X k s + (tally D.paid k s - tally D.price k s)) =
      (Y k s - tally D.paid k s) + (tally D.price k s - X k s) by ring,add_div]
    exact (abs_add_le _ _).trans (add_le_add (hy s) (hx s))

theorem forecast {X : Count} {x : ℝ} (hx : Forecast X x) :
    Forecast (fun k s => X k s + tally D.paid k s - tally D.price k s) x := by
  have a : Update (fun k s => X k s + tally D.paid k s - tally D.price k s) X := by
    refine ⟨D.noise,0,Eventually.of_forall ?_⟩
    intro k s
    rw [D.value,← add_sub_assoc,sub_self,abs_zero,zero_div]
  exact hx.step a

end Stream

/-- A distribution on one history may be represented by an arbitrary
finite set of internal orders with a common set of choices at each.
No independence between different trials is required. -/
theorem conditional_slots {Ω H : Type} [Fintype Ω] (obs : Ω → H)
    (paid price : Ω → ℝ)
    (deals : ∀ h, ∃ (B : Type) (_ : Fintype B) (n : ℕ)
      (e : (B × Fin n) ≃ {s : Ω // obs s = h}),
      ∀ b, ∑ i : Fin n, paid (e (b,i)).1 = ∑ i : Fin n, price (e (b,i)).1) :
    Cond (fun _ => 1) obs paid price := by
  classical
  intro h
  obtain ⟨B,inst,n,e,m⟩ := deals h
  have project (f : Ω → ℝ) : Regroup.expect (onHistory (fun _ => 1) obs h) f =
      ∑ b, ∑ i : Fin n, f (e (b,i)).1 := by
    rw [← Fintype.sum_prod_type' (fun b i => f (e (b,i)).1)]
    have z := Equiv.sum_comp e (fun s => f s.1)
    rw [z]
    simp [Regroup.expect,onHistory,ite_mul,← Finset.sum_filter]
    exact Finset.sum_subtype _ (by simp) _
  rw [project,project]
  exact sum_congr rfl (fun b _ => m b)

end
end HeapBounds.Inventory

#print axioms HeapBounds.Inventory.Stream.orthogonal
#print axioms HeapBounds.Inventory.Stream.update
#print axioms HeapBounds.Inventory.conditional_slots

