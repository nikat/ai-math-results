import HeapBounds.NavScan

/-! Decomposition for an exposed child and for an unexposed pair. -/
namespace HeapBounds.Upper.Nav
open Truncation Truncation.Routing Truncation.Concrete Guard.Letter Guard.Mark Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option Elab.async false

def credit (m : ℕ) (w : Word) := (w.length:ℝ) + signal m w []
def debit (m : ℕ) (w : Word) := credit m w - (if w = [] then 0 else 1)

theorem leading (m : ℕ) (a : Bool) (w : Word) :
    credit m (a::w) = 1 + debit m (a::w) := by simp [debit]

theorem zero_debit (m : ℕ) : debit m [] = 0 := by simp [debit,credit,lastHigh]

theorem high_debit (m : ℕ) (w : Word) : debit m (true::w) = 1 + debit m w := by
  cases w <;> simp [debit,credit,signal,lastHigh]; ring

theorem low_debit (m : ℕ) (w : Word) :
    debit m (false::w) =
      ph m * (1 + debit m w) + 2 * pl m * credit m w := by
  cases w with
  | nil => simp [debit,credit,signal,lastHigh]
  | cons a w =>
    rw [leading m a,← add_mul,ph_pl,one_mul]
    simp [debit,credit,signal,lastHigh]
    ring

theorem twin (m : ℕ) (w : Word) (f g : Guard.Price) :
    Guard.cost m (letters w) (D false) f g =
      debit m w + read m w true f + read m w false g ∧
    Guard.cost m (letters w) U f g = credit m w +
      (read m w true f + read m w false f) / 2 + (read m w true g + read m w false g) / 2 := by
  induction w generalizing f g with
  | nil =>
    simp [Guard.cost,read,scan,zero_debit,credit,lastHigh,letters]
  | cons a w ih =>
    have direct (f g : Guard.Price) :
        Guard.cost m (letters (a::w)) (D false) f g =
          debit m (a::w) + read m (a::w) true f + read m (a::w) false g := by
      cases a
      · change Guard.cost m (L::letters w) (D false) f g = _
        rw [ordinaryL,(ih _ _).1,(ih _ _).2,low_debit,readLow,readAway]
        simp only [Prob.combine,Prob.reciprocal]
        change ph m * _ + (1 - ph m) * _ = _
        rw [show 1 - ph m = 2*pl m by linarith only [ph_pl m]]
        ring
      · change Guard.cost m (H::letters w) (D false) f g = _
        rw [ordinaryH,(ih _ _).1,high_debit,readActive,readIdle]
        ring
    refine ⟨direct f g,?_⟩
    change Guard.cost m ((if a then H else L)::letters w) U f g = _
    rw [unknownCost]
    change 1 + Prob.half.combine (Guard.cost m (letters (a::w)) (D false) f g)
      (Guard.cost m (letters (a::w)) (D false) g f) = _
    rw [direct,direct,leading]
    simp only [Prob.half,Prob.reciprocal,Prob.combine,Nat.cast_ofNat]
    ring

end
end HeapBounds.Upper.Nav
