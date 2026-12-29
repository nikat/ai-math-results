import HeapBounds.FrequencyLaw63

/-! Integer evaluation of the selected mass. The two draws use the
same residual law but different treatment of the touched side. -/
namespace HeapBounds.Truncation.Concrete.Count
open Boundary
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 350000

def lowPart (b : Bool) (i : ℕ) (z y : thirtyOne.S) :=
  let test := scoreV (thirtyOne.unknown z y)
  if test then mul (ratio 1 2 (by decide)) (add (side b i z) (side b i y)) else nat 0

theorem lowPart_val (b : Bool) (i : ℕ) (z y : thirtyOne.S) :
    (lowPart b i z y).val = returned b i (.inl z) y := by
  change _ = Dist.indicator scoreV (thirtyOne.unknown z y) * avg b i z y
  unfold lowPart Dist.indicator avg score
  dsimp only
  split <;> simp [ratio_val]
  ring

def fee (b : Bool) (i : ℕ) (z : thirtyOne.S ⊕ thirtyOne.Pending) (y : thirtyOne.S) :=
  match z with
  | .inl x => lowPart b i x y
  | .inr _ => nat 0

theorem fee_val (b : Bool) (i : ℕ) (z : thirtyOne.S ⊕ thirtyOne.Pending) (y : thirtyOne.S) :
    (fee b i z y).val = returned b i z y := by
  cases z with
  | inl x => exact lowPart_val b i x y
  | inr x => change (nat 0).val = 0*(0:ℝ); simp

theorem ordinary_val (b : Bool) (i : ℕ) (z : thirtyOne.S ⊕ thirtyOne.Pending) :
    (unpack (fee b i z)).val = residual.eval (returned b i z) :=
  (unpack_val (fee b i z)).trans (congrArg residual.eval (funext (fee_val b i z)))

def portion (b : Bool) (i : ℕ) (x : thirtyOne.S) :=
  if right31 x then (level31.low true x).run (fun z => fee b i z anchor)
  else mul (share x) ((level31.low true x).run (fun z => unpack (fee b i z)))

theorem portion_val (b : Bool) (i : ℕ) (x : thirtyOne.S) :
    (portion b i x).val =
      Dist.indicator right31 x * givenLeft b i x + (share x).val * givenResidual b i x := by
  unfold portion
  have a : ((level31.low true x).run (fun z => fee b i z anchor)).val = givenLeft b i x := by
    rw [Exact.ok]
    exact congrArg (thirtyOne.low true x).out.eval (funext (fun z => fee_val b i z anchor))
  have c : ((level31.low true x).run (fun z => unpack (fee b i z))).val = givenResidual b i x := by
    rw [Exact.ok]
    exact congrArg (thirtyOne.low true x).out.eval (funext (ordinary_val b i))
  cases h : right31 x <;> simp [h,a,c,share,Dist.indicator]

def result (b : Bool) (i : ℕ) :=
  mul (ratio 62 63 (by decide)) (all31.run (portion b i))

theorem result_val (b : Bool) (i : ℕ) : (result b i).val = law63.eval (event b i) := by
  refine Eq.trans ?_ (reduce b i).symm
  rw [result,mul_val,ratio_val,Exact.ok,congrArg law31.eval (funext (portion_val b i))]
  push_cast
  apply congrArg ((62/63:ℝ) * ·)
  rw [Dist.add]
  exact congrArg₂ (· + ·) (right_law (givenLeft b i)) (residual_law (givenResidual b i))

end
end HeapBounds.Truncation.Concrete.Count
#print axioms HeapBounds.Truncation.Concrete.Count.result_val
