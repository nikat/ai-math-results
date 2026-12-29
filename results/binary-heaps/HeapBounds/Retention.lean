import HeapBounds.GuardLaw
import HeapBounds.Pricing

/-! Two successive losses in an ordinary insertion. After excluding
the highest slot, the selected child has m-1 keys left in the shuffle,
and its sibling has m. The average is over both the residual orders and
the positions of the incoming label. -/

namespace HeapBounds.Guard.Retention
open HeapBounds.Shuffle Finset Local
noncomputable section

/-- The incoming key is below the old maximum (already removed), and
at least one selected-side key appears before it in the residual order. -/
def retained (s : Side) (x : ℕ) (z : Local.Order) :=
  (weaves [x] z).filter fun w => 0 < gapRank s w (w.idxOf x)

theorem count (s : Side) (x : ℕ) (z : Local.Order) (hx : x ∉ z) :
    ((retained s x z).card : ℝ) =
      gaps s (fun i => if 0 < i then (1:ℝ) else 0) z := by
  rw [← singleton_gaps x s z hx, sum_boole]
  rfl

/-- The omitted top slot is included in the denominator. -/
def fraction (m : ℕ) (s : Side) (x : ℕ) (A B : Finset Local.Order) : ℝ :=
  average (pool A B) (fun z => ((retained s x z).card : ℝ)) / (2*(m:ℝ)+1)

theorem two_losses {s : Side} {k x : ℕ} {A B : Finset Local.Order}
    (ha : Family s true k A) (hb : Family s false (k+1) B)
    (na : A.Nonempty) (nb : B.Nonempty) (hx : ∀ z ∈ pool A B, x ∉ z) :
    fraction (k+1) s x A B =
      (2*((k:ℝ)+1)/(2*(k+1)+1)) * (k/(k+1)) := by
  have eq : average (pool A B) (fun z => ((retained s x z).card : ℝ)) =
      average (pool A B) (gaps s (fun i => if 0 < i then (1:ℝ) else 0)) := by
    unfold average
    rw [sum_congr rfl (fun z hz => count s x z (hx z hz))]
  rw [fraction,eq,average_gaps ha hb na nb,sum_range_succ']
  simp only [Nat.zero_lt_succ,ite_true,lt_self_iff_false,ite_false,sum_const,
    card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

theorem w6 {s : Side} {x : ℕ} {A B : Finset Local.Order}
    (ha : Family s true 62 A) (hb : Family s false 63 B)
    (na : A.Nonempty) (nb : B.Nonempty) (hx : ∀ z ∈ pool A B, x ∉ z) :
    Pricing.v * fraction 63 s x A B = Pricing.w6 := by
  rw [two_losses ha hb na nb hx,Pricing.w6]
  push_cast
  ring

theorem w7 {s : Side} {x : ℕ} {A B : Finset Local.Order}
    (ha : Family s true 126 A) (hb : Family s false 127 B)
    (na : A.Nonempty) (nb : B.Nonempty) (hx : ∀ z ∈ pool A B, x ∉ z) :
    Pricing.w6 * fraction 127 s x A B = Pricing.w7 := by
  rw [two_losses ha hb na nb hx,Pricing.w7]
  push_cast
  ring

/-- Each residual order contributes exactly 2m insertion slots after
the top slot is removed. The singleton shuffle has no multiplicities. -/
theorem slots {s : Side} {k x : ℕ} {A B : Finset Local.Order}
    (ha : Family s true k A) (hb : Family s false (k+1) B)
    {z : Local.Order} (hz : z ∈ pool A B) (hx : x ∉ z) :
    (weaves [x] z).card + 1 = 2*(k+1)+1 := by
  let pick := fun i : ℕ => decide (i = x)
  have hu : Shuffle.Pure pick true [x] := by simp [Shuffle.Pure,pick]
  have hv : Shuffle.Pure pick false z := by
    intro i hi
    simp only [pick,decide_eq_false_iff_not]
    exact fun e => hx (e ▸ hi)
  have len (w : Local.Order) : w.length = (left s w).length + (right s w).length := by
    induction w with
    | nil => rfl
    | cons a w ih =>
      unfold left right at *
      cases h : s a <;> simp [h] <;> omega
  obtain ⟨hl,hr⟩ := (mem_pool ha hb z).mp hz
  rw [card_weaves hu hv,List.length_singleton,Nat.choose_one_right,len z,
    (ha _ hl).2,(hb _ hr).2]
  omega

end
end HeapBounds.Guard.Retention
#print axioms HeapBounds.Guard.Retention.two_losses
#print axioms HeapBounds.Guard.Retention.w6
#print axioms HeapBounds.Guard.Retention.w7
#print axioms HeapBounds.Guard.Retention.slots
