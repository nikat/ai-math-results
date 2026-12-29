import HeapBounds.SourceDefs

namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Clearing the conditional denominators. In the two right classes
the high call and the class test both act on the winning child. -/

def filter : Source → layer5.S → Bool
  | .low => scoreX
  | .nine => scoreZ
  | _ => scoreV

def valueD (f g : S31 → ℝ) : thirtyOne.Next → ℝ
  | .inl (.d x y) => Dist.indicator Marginal.prefix31 x * f x * g y
  | _ => 0

def average (f g : S31 → ℝ) : thirtyOne.Next → ℝ
  | .inr (.u x y) => Prob.half.combine (f x * g y) (f y * g x)
  | _ => 0

def valueU (p : layer5.S → Bool) (f g : S31 → ℝ) (x : layer5.S) :=
  Dist.indicator p x * average f g x

def valueAt (s : Source) (f g : S31 → ℝ) : layer5.S → ℝ :=
  if isDirected s then valueD f g else valueU (filter s) (focus s f) g

def test (f g : S31 → ℝ) (t : Two) := f t.1 * g t.2
def testD (f g : S31 → ℝ) (x : thirtyOne.Directed) :=
  (project (.inl x)).eval (test f g)

variable (f g : S31 → ℝ)

private theorem child_prefix (x y : S31) :
    Dist.indicator highPrefix (known x y) = Dist.indicator Marginal.prefix31 x := by
  rcases x with (⟨r,s⟩|⟨i,r,s⟩)|t
  · rcases r with (⟨u,v⟩|⟨i,u,v⟩)|t
    · rcases u with (⟨w,p⟩|⟨i,w,p⟩)|t <;> rfl
    · rfl
    · rfl
  · rfl
  · rfl

private theorem direct :
    (projected .directed).eval (test f g) * (379/29295) = law63.eval (valueD f g) := by
  have e : 0 < law63.probability highPrefix := by rw [highPrefix_probability]; norm_num
  rw [← highPrefix_probability]
  change (law63.given highPrefix).eval (fun x => testD f g (asKnown layer5 default63 x)) * _ = _
  rw [Dist.given_eval _ _ e]
  apply congrArg law63.eval
  funext x
  rcases x with (⟨a,b⟩|⟨i,a,b⟩)|z
  · change Dist.indicator highPrefix (known a b) * (f a * g b) = _
    rw [child_prefix,← mul_assoc]
    rfl
  · exact zero_mul _
  · exact zero_mul _

private theorem unseen (p : layer5.S → Bool) (a : ℝ)
    (e : law63.probability p = a) (hp : 0 < a)
    (hu : ∀ x, p x = true → ∃ y z, x = thirtyOne.unknown y z) :
    ((law63.given p).bind project).eval (test f g) * a = law63.eval (valueU p f g) := by
  rw [← e] at hp ⊢
  change (law63.given p).eval (fun x => (project x).eval (test f g)) * _ = _
  rw [Dist.given_eval _ _ hp]
  apply congrArg law63.eval
  funext x
  by_cases hx : p x = true
  · obtain ⟨u,v,rfl⟩ := hu _ hx
    rfl
  · simp [valueU,Dist.indicator,hx]

private theorem vp : 0 < Pricing.v := by
  norm_num [Pricing.v,Pricing.t,Pricing.x,Pricing.z]

private theorem hv : 0 < law63.probability scoreV := by
  rw [scoreV_probability]
  exact vp

private theorem left (i : ℕ) (a : ℝ)
    (e : orientedV.probability (Dist.eqClass exposureClass i) = a) (hp : 0 < a) :
    (orientedV.given (Dist.eqClass exposureClass i)).eval (testD f g) * (Pricing.v * a) =
      law63.eval (valueU scoreV (expose i f) g) := by
  let w : thirtyOne.Directed → ℝ := fun z =>
    Dist.indicator (Dist.eqClass exposureClass i) z * testD f g z
  have h : orientedV.eval w = pool5.eval (average (expose i f) g) := by
    let d := pool5.bind thirtyOne.exposed
    let u : Option thirtyOne.Directed → ℝ := fun x => w (x.getD default63)
    have hd : d.probability Option.isSome = 1 := orientation_all hv
    have hd' : 0 < d.probability Option.isSome := hd.symm ▸ one_pos
    change (d.given Option.isSome).eval u = _
    rw [← mul_one ((d.given Option.isSome).eval u),← hd,Dist.given_eval _ _ hd']
    apply pool_same hv (fun x => (thirtyOne.exposed x).eval fun z =>
      Dist.indicator Option.isSome z * u z)
    intro x hx
    obtain ⟨x,y,rfl⟩ := active x hx
    have eq (x y : S31) : w (.d x y) = expose i f x * g y := by
      change Dist.indicator (Dist.eqClass exposureClass i) (.d x y) * (f x * g y) = _
      simp only [expose,Dist.indicator,Dist.eqClass,exposed x y,mul_assoc]
      rfl
    change Prob.half.combine (1 * w (.d x y)) (1 * w (.d y x)) = _
    rw [one_mul,one_mul,eq,eq]
    rfl
  erw [mul_comm Pricing.v,← mul_assoc,← Dist.portion_eq _ _ e hp,← scoreV_probability]
  change orientedV.eval w * _ = _
  rw [h]
  exact Dist.given_eval law63 scoreV hv _

private theorem right (i : ℕ) (a : ℝ)
    (e : high5.probability (Dist.eqClass losingClass i) = a) (hp : 0 < a) :
    (high5.given (Dist.eqClass losingClass i)).eval (testD f g) * (Pricing.v * a) =
      law63.eval (valueU scoreV (lose i f) g) := by
  let w : thirtyOne.Directed → ℝ := fun z =>
    Dist.indicator (Dist.eqClass losingClass i) z * testD f g z
  have h : high5.eval w = pool5.eval (average (lose i f) g) := by
    apply pool_same hv (fun x =>
      (layer5.high true x).out.eval (fun z => w (asKnown layer5 default63 z)))
    intro x hx
    obtain ⟨x,y,rfl⟩ := active x hx
    have eq (x y : S31) :
        (thirtyOne.high true x).out.eval (fun z => w (.d z y)) = lose i f x * g y := by
      rw [lose,← Dist.scale_right]
      apply congrArg (thirtyOne.high true x).out.eval
      funext z
      change Dist.indicator (Dist.eqClass losingClass i) (.d z y) * (f z * g y) = _
      simp only [Dist.indicator,Dist.eqClass,lost z y,mul_assoc]
      rfl
    change Prob.half.combine ((thirtyOne.high true x).out.eval fun z => w (.d z y))
      ((thirtyOne.high true y).out.eval fun z => w (.d z x)) = _
    rw [eq,eq]
    rfl
  erw [mul_comm Pricing.v,← mul_assoc,← Dist.portion_eq _ _ e hp,← scoreV_probability]
  change high5.eval w * _ = _
  rw [h]
  exact Dist.given_eval law63 scoreV hv _

theorem uncondition (s : Source) (ho : s ≠ .oriented) (hs : s ≠ .safe) :
    (projected s).eval (test f g) * prob s = law63.eval (valueAt s f g) := by
  cases s with
  | oriented => exact False.elim (ho rfl)
  | safe => exact False.elim (hs rfl)
  | directed => exact direct f g
  | low => exact unseen f g scoreX Pricing.x scoreX_probability (by norm_num [Pricing.x]) Unique.Short.low_shape
  | nine =>
    apply unseen f g scoreZ Pricing.z scoreZ_probability (by norm_num [Pricing.z])
    intro x hx
    rcases x with z | (⟨a,b⟩|⟨a,b⟩)
    · contradiction
    · exact ⟨a,b,rfl⟩
    · contradiction
  | pool => exact unseen f g scoreV Pricing.v scoreV_probability vp active
  | left0 => exact left f g 0 l₀ Stake.classes.l0 (by norm_num [l₀])
  | left1 => exact left f g 1 l₁ Stake.classes.l1 (by norm_num [l₁])
  | right0 => exact right f g 0 r₀ Stake.classes.r0 (by norm_num [r₀])
  | right1 => exact right f g 1 r₁ Stake.classes.r1 (by norm_num [r₁])

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge
