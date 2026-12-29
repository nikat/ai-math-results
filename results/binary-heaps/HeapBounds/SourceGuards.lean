import HeapBounds.SourceFilter

/-! For the selected pair, only the ordinary orientation can
contribute to the prefix event or the unreserved events. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

variable (s : Source) (f g : S31 → ℝ)

theorem dirAt (h : isDirected s = true) : valueAt s f g = valueD f g :=
  ite_eq_left h

theorem undirAt (h : ¬ isDirected s = true) :
    valueAt s f g = valueU (filter s) (focus s f) g :=
  ite_eq_right h

private theorem zeroE (j : Bool) (u : K31) (v : S31) :
    valueAt s f g (.inl (.e j u v)) = 0 := by
  by_cases h : isDirected s = true
  · rw [dirAt s f g h]; rfl
  · rw [undirAt s f g h]; exact mul_zero _

private theorem zeroD (u v : S31) (hu : Marginal.prefix31 u = false) :
    valueAt s f g (thirtyOne.dir u v) = 0 := by
  by_cases h : isDirected s = true
  · rw [dirAt s f g h]
    simp [valueD,Level.dir,Dist.indicator,hu]
  · rw [undirAt s f g h]; exact mul_zero _

private theorem first (y : fifteen.S) (o : S31) :
    (unsealed.vacant true (.e false (.d (code 12) y) o)).out.eval (valueAt s f g) = 0 := by
  let hi := (thirtyOne.J true (.d (code 12) y)).out.eval fun z =>
    valueAt s f g (.inl (.e false z o))
  let lo := (fifteen.low true (code 12)).out.eval fun z =>
    valueAt s f g (thirtyOne.dir (fifteen.returned y z) o)
  change (Prob.reciprocal 63).combine hi ((Prob.reciprocal 62).combine hi lo) = 0
  have h (z : fifteen.S ⊕ fifteen.Pending) :
      valueAt s f g (thirtyOne.dir (fifteen.returned y z) o) = 0 :=
    zeroD s f g _ _ (by cases z <;> rfl)
  simp only [hi,lo,h,zeroE,Dist.const,Prob.combine,mul_zero,add_zero]

private theorem second (x : K31) (y : fifteen.S) :
    (unsealed.vacant true (.e true x (.inl (.d (code 12) y)))).out.eval (valueAt s f g) = 0 := by
  let l : S31 := .inl (.d (code 12) y)
  let hi := (thirtyOne.J true x).out.eval fun z => valueAt s f g (.inl (.e true z l))
  let mid := (thirtyOne.J true x).out.eval fun z => valueAt s f g (thirtyOne.dir l (.inl z))
  let lo := (thirtyOne.K true x).out.eval fun z => valueAt s f g (thirtyOne.dir l z)
  change (Prob.reciprocal 63).combine hi
    ((Prob.reciprocal 62).combine hi ((Prob.reciprocal 31).combine mid lo)) = 0
  have h (z : S31) : valueAt s f g (thirtyOne.dir l z) = 0 := zeroD s f g _ _ rfl
  simp only [hi,mid,lo,h,zeroE,Dist.const,Prob.combine,mul_zero,add_zero]

def evalOrd (x y : S31) : ℝ :=
  (unsealed.vacant true (.d x y)).out.eval (valueAt s f g)

theorem evalSelected (l r : K31) (hl : left31 (.inl l) = true) :
    (selected (l,r)).eval (valueAt s f g) = 1/2 * evalOrd s f g (.inl r) (.inl l) := by
  obtain ⟨y,rfl⟩ := Marginal.left_shape _ hl
  let t : K31 := .d (code 12) y
  change Prob.half.combine ((Prob.ratio 30 61 (by decide)).combine
      ((unsealed.vacant true (.e false t (.inl r))).out.eval (valueAt s f g))
      ((unsealed.vacant true (.e true r (.inl t))).out.eval (valueAt s f g)))
    (evalOrd s f g (.inl r) (.inl t)) = _
  simp only [t,first,second,Prob.half,Prob.reciprocal,Prob.combine]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge
