import MSSC.PackRoundEvents

/-! The selection compares corrected counts. A good trial in the
smaller family suffices even though the scan also tests composites. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter MSSC.FloorFilter.Packed MSSC.Pack

variable {C K : Nat} (g : DataSet C K) (cs : List Lane) (live : Fin C → Bool)

def ExactScores (B l r : Nat) (f : Select.Choice → Int) : Prop :=
  ∀ a, Inside (upper B (radix l)) a →
    ∃ κ : Fin C → Nat, (∀ c, κ c ∣ 2^r) ∧ f a = score g ((l,a)::cs) live κ r

def Minimizes (U : Nat) (f : Select.Choice → Int) (a : Select.Choice) : Prop :=
  Inside U a ∧ ∀ b, Inside U b → f a ≤ f b

variable {B l r : Nat} {f : Select.Choice → Int}

theorem ExactScores.eq (good : Good cs) (v : ExactScores g cs live B l r f)
    {a : Select.Choice} (aok : Inside (upper B (radix l)) a) :
    f a = (↑(2^r : Nat) : Int) * (over live (trueCount g) +
      (↑(Select.score (radix l) (active g cs live) a) : Int)) := by
  obtain ⟨κ,div,h⟩ := v a aok
  rw [h,score_eq g _ live div (lanes.mpr ⟨aok.1,good⟩),trial_eq]

theorem ExactScores.mono (good : Good cs) (v : ExactScores g cs live B l r f)
    {a b : Select.Choice} (aok : Inside (upper B (radix l)) a)
    (bok : Inside (upper B (radix l)) b) (le : f a ≤ f b) :
    Select.score (radix l) (active g cs live) a ≤ Select.score (radix l) (active g cs live) b := by
  rw [v.eq g cs live good aok,v.eq g cs live good bok] at le
  have pos : (0:Int) < ↑(2^r : Nat) := by have := Nat.two_pow_pos r; omega
  have := Int.le_of_add_le_add_left (Int.le_of_mul_le_mul_left le pos)
  omega

theorem one_step (hb : 0 < B) (bound : ∀ c u, (gap g c u).natAbs < 2^B)
    (good : Good cs) (v : ExactScores g cs live B l r f)
    {a : Select.Choice} (best : Minimizes (upper B (radix l)) f a) :
    2^l * Select.total (active g ((l,a)::cs) live) ≤ Select.total (active g cs live) := by
  obtain ⟨inSet,upperBound⟩ := choose_spec B l hb _ (small g cs live B bound)
  have box := trials_inside inSet
  have mono := v.mono g cs live good best.1 box (best.2 _ box)
  have b := Nat.le_trans (Nat.mul_le_mul_left _ mono) upperBound
  rw [radix,Nat.mul_assoc] at b
  rw [active_more]
  change 2^l * Select.score (radix l) (active g cs live) a ≤ _
  unfold radix
  omega

end MSSC.Edition2.Rounds
