import HeapBounds.EdgeShortData
import HeapBounds.ScoreClasses
import HeapBounds.FrequencySide

/-! Two of the ten sources can be priced from the others.
The oriented source has already paid one comparison on a nonempty
word. The unreserved source splits into the three score classes. -/
namespace HeapBounds.Truncation.Concrete.Count.Unique.Short
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxRecDepth 18000
set_option maxHeartbeats 3500000
set_option Elab.async false

def debit (w : Guard.Word) : ℝ := if w = [] then 0 else 1

theorem ordered_eq (x y : thirtyOne.S) (w : Guard.Word) :
    Prob.half.combine (run5.quote (thirtyOne.dir x y) w)
      (run5.quote (thirtyOne.dir y x) w) =
      run5.quote (thirtyOne.unknown x y) w - debit w := by
  cases w with
  | nil =>
    change Prob.half.combine (0+(thirtyOne.finish x + thirtyOne.finish y))
      (0+(thirtyOne.finish y + thirtyOne.finish x)) =
      0+(thirtyOne.finish x+thirtyOne.finish y)-0
    norm_num [Prob.combine,Prob.half,Prob.reciprocal]
    ring
  | cons a w =>
    let f := fun z => run5.quote z w
    erw [Machine.price,Machine.price,Machine.price]
    cases a
    · simp only [letter]
      erw [Erase.sealPrice,Erase.sealPrice,Erase.sealPrice]
      let g := fun z => (0:ℝ)+f z
      change Prob.half.combine ((thirtyOne.orderedL true x y).price g)
        ((thirtyOne.orderedL true y x).price g) =
        (Prob.half.combine (thirtyOne.orderedL true x y).fee
          (thirtyOne.orderedL true y x).fee + ↑(1:ℕ)) +
        Prob.half.combine ((thirtyOne.orderedL true x y).out.eval g)
          ((thirtyOne.orderedL true y x).out.eval g) - 1
      simp only [Step.price,Prob.combine,Nat.cast_one]
      ring
    · let v := fun x => (thirtyOne.high true x).fee
      let t := fun x y => (thirtyOne.high true x).out.eval fun z => f (thirtyOne.dir z y)
      change Prob.half.combine (v x + ↑(1:ℕ) + t x y) (v y + ↑(1:ℕ) + t y x) =
        Prob.half.combine (v x + ↑(2:ℕ)) (v y + ↑(2:ℕ)) + Prob.half.combine (t x y) (t y x) - 1
      simp only [Prob.combine,Nat.cast_one,Nat.cast_ofNat]
      ring

theorem low_shape (x : layer5.S) (h : scoreX x = true) :
    ∃ y z, x = thirtyOne.unknown y z := by
  rcases x with w | (⟨x,y⟩|⟨x,y⟩)
  · contradiction
  · exact ⟨x,y,rfl⟩
  · contradiction

theorem orient (w : Guard.Word) :
    plainCost (inputs .oriented) w = plainCost (inputs .low) w - debit w := by
  have h : 0 < law63.probability scoreX := by
    rw [scoreX_probability]
    norm_num [Pricing.x]
  let d := classX.bind thirtyOne.exposed
  let f : Option thirtyOne.Directed → ℝ := fun x => run5.quote (.inl (x.getD default63)) w
  have hd : d.probability Option.isSome = 1 := by
    apply Dist.constant_given law63 scoreX h
      (fun x => (thirtyOne.exposed x).probability Option.isSome) 1
    intro x hx
    obtain ⟨a,b,rfl⟩ := low_shape x hx
    change Prob.half.combine 1 1 = 1
    simp [Prob.combine]
  have hp : 0 < d.probability Option.isSome := hd.symm ▸ one_pos
  change (d.given Option.isSome).eval f = classX.eval (fun x => run5.quote x w) - debit w
  rw [← mul_one ((d.given Option.isSome).eval f),← hd,Dist.given_eval _ _ hp,
    ← classX.const (debit w),← Dist.sub]
  let g := fun x : layer5.S => (thirtyOne.exposed x).eval fun z => Dist.indicator Option.isSome z * f z
  apply mul_right_cancel₀ h.ne'
  change (law63.given scoreX).eval g * _ = (law63.given scoreX).eval _ * _
  rw [Dist.given_eval _ _ h,Dist.given_eval _ _ h]
  apply congrArg law63.eval
  funext x
  by_cases hx : scoreX x = true
  · obtain ⟨a,b,rfl⟩ := low_shape x hx
    congr 1
    change Prob.half.combine (1 * run5.quote (thirtyOne.dir a b) w)
      (1 * run5.quote (thirtyOne.dir b a) w) = _
    rw [one_mul,one_mul]
    exact ordered_eq a b w
  · simp [Dist.indicator,hx]

theorem safe (w : Guard.Word) :
    plainCost (inputs .safe) w =
      (Pricing.v * plainCost (inputs .pool) w + Pricing.x * plainCost (inputs .low) w +
        Pricing.z * plainCost (inputs .nine) w) / Pricing.t := by
  have e := congrFun formationRight_exact w
  change Pricing.t/Pricing.v * plainCost (inputs .safe) w +
    1 * (-Pricing.x/Pricing.v * plainCost (inputs .low) w +
         -Pricing.z/Pricing.v * plainCost (inputs .nine) w) = plainCost (inputs .pool) w at e
  have tv : Pricing.v ≠ 0 := by norm_num [Pricing.v,Pricing.t,Pricing.x,Pricing.z]
  have tt : Pricing.t ≠ 0 := by norm_num [Pricing.t]
  field_simp at e ⊢
  linarith

end
end HeapBounds.Truncation.Concrete.Count.Unique.Short
