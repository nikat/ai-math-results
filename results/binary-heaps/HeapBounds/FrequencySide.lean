import HeapBounds.FrequencyLaw

/-! Probability of a selected visit class as a single observable of
an oriented 31-key side, before the conditioning at size 63. -/
namespace HeapBounds.Truncation.Concrete.Count
open Boundary
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

def dummy : thirtyOne.S := .inl default31

def ind (b : Bool) : Part := nat b.toNat

theorem ind_val {S : Type} (P : S → Bool) (x : S) :
    (ind (P x)).val = Dist.indicator P x := by
  unfold Dist.indicator
  cases P x <;> simp [ind]

def side (right : Bool) (i : ℕ) (x : thirtyOne.S) : Part :=
  if right then
    (level31.high true x).run (fun z => ind (losingClass (.d z dummy) == i))
  else ind (exposureClass (.d x dummy) == i)

def score (b : Bool) (i : ℕ) (x : thirtyOne.S) := (side b i x).val

def avg (b : Bool) (i : ℕ) (x y : thirtyOne.S) := (score b i x + score b i y)/2

def observation (b : Bool) (i : ℕ) : thirtyOne.Next → ℝ
  | .inr (.u x y) => avg b i x y
  | _ => 0

def event (b : Bool) (i : ℕ) (x : layer5.S) :=
  Dist.indicator scoreV x * observation b i x

def classMass (b : Bool) (i : ℕ) : ℝ :=
  if b then high5.probability (Dist.eqClass losingClass i)
  else orientedV.probability (Dist.eqClass exposureClass i)

theorem exposed (z y : thirtyOne.S) :
    exposureClass (.d z y) = exposureClass (.d z dummy) := by
  rcases z with x | (⟨a,b⟩|⟨a,b⟩) <;> rfl

theorem lost (z y : thirtyOne.S) : losingClass (.d z y) = losingClass (.d z dummy) := by
  rcases z with (⟨r,s⟩|⟨i,r,s⟩)|t
  · rcases r with (⟨u,v⟩|⟨i,u,v⟩)|t
    · rcases u with (⟨w,p⟩|⟨i,w,p⟩)|t <;> rfl
    · rfl
    · rfl
  · rfl
  · rfl

theorem high_score (z y : thirtyOne.S) (i : ℕ) :
    (thirtyOne.high true z).out.eval (fun t =>
      Dist.indicator (Dist.eqClass losingClass i) (.d t y)) = score true i z := by
  simp only [score,side,ite_true,Exact.ok]
  apply congrArg (thirtyOne.high true z).out.eval
  funext t
  rw [← ind_val]
  simp only [Dist.eqClass,lost t y]

theorem low_score (z y : thirtyOne.S) (i : ℕ) :
    Dist.indicator (Dist.eqClass exposureClass i) (.d z y) = score false i z := by
  rw [← ind_val]
  simp only [Dist.eqClass,exposed z y,score,side,Bool.false_eq_true,ite_false]

theorem fair_eq (a b : ℝ) : Prob.half.combine a b = (a+b)/2 := by
  norm_num [Prob.half,Prob.reciprocal,Prob.combine]
  ring

theorem active (x : layer5.S) (h : scoreV x = true) :
    ∃ y z, x = thirtyOne.unknown y z := by
  rcases x with w | (⟨x,y⟩|⟨x,y⟩)
  · contradiction
  · exact ⟨x,y,rfl⟩
  · contradiction

theorem pool_same (hv : 0 < law63.probability scoreV) (f g : layer5.S → ℝ)
    (h : ∀ x, scoreV x = true → f x = g x) :
    pool5.eval f = pool5.eval g := by
  apply mul_right_cancel₀ hv.ne'
  change (law63.given scoreV).eval f * _ = (law63.given scoreV).eval g * _
  rw [Dist.given_eval _ _ hv,Dist.given_eval _ _ hv]
  apply congrArg law63.eval
  funext x
  by_cases hx : scoreV x = true
  · rw [h x hx]
  · simp [Dist.indicator,hx]

theorem orientation_all (hv : 0 < law63.probability scoreV) :
    (pool5.bind thirtyOne.exposed).probability Option.isSome = 1 := by
  apply Dist.constant_given law63 scoreV hv
    (fun x => (thirtyOne.exposed x).probability Option.isSome) 1
  intro x hx
  obtain ⟨a,b,rfl⟩ := active x hx
  change Prob.half.combine 1 1 = 1
  simp [Prob.combine]

theorem normalized (hv : 0 < law63.probability scoreV) (b : Bool) (i : ℕ) :
    classMass b i * law63.probability scoreV = law63.eval (event b i) := by
  have e : classMass b i = pool5.eval (observation b i) := by
    cases b
    · let d := pool5.bind thirtyOne.exposed
      let f : Option thirtyOne.Directed → ℝ := fun x =>
        Dist.indicator (Dist.eqClass exposureClass i) (x.getD default63)
      have hd : d.probability Option.isSome = 1 := orientation_all hv
      have hp : 0 < d.probability Option.isSome := hd.symm ▸ one_pos
      change (d.given Option.isSome).eval f = _
      rw [← mul_one ((d.given Option.isSome).eval f),← hd,Dist.given_eval _ _ hp]
      apply pool_same hv (fun x => (thirtyOne.exposed x).eval fun z =>
        Dist.indicator Option.isSome z * f z)
      intro x hx
      obtain ⟨a,b,rfl⟩ := active x hx
      change Prob.half.combine
        (1 * Dist.indicator (Dist.eqClass exposureClass i) (.d a b))
        (1 * Dist.indicator (Dist.eqClass exposureClass i) (.d b a)) = avg false i a b
      rw [one_mul,one_mul,low_score,low_score,fair_eq]
      rfl
    · apply pool_same hv (fun x => (layer5.high true x).out.eval (fun z =>
        Dist.indicator (Dist.eqClass losingClass i) (asKnown layer5 default63 z)))
      intro x hx
      obtain ⟨a,b,rfl⟩ := active x hx
      change Prob.half.combine
        ((thirtyOne.high true a).out.eval fun z => Dist.indicator (Dist.eqClass losingClass i) (.d z b))
        ((thirtyOne.high true b).out.eval fun z => Dist.indicator (Dist.eqClass losingClass i) (.d z a))
        = avg true i a b
      rw [high_score,high_score,fair_eq]
      rfl
  rw [e]
  exact Dist.given_eval law63 scoreV hv _

end
end HeapBounds.Truncation.Concrete.Count
#print axioms HeapBounds.Truncation.Concrete.Count.normalized
