import HeapBounds.Tally31

/-!
# Conservation through the 63-key formation

The reserved pairs retain their joint distribution. The left block
has no right prefix and its next high return has a directed prefix.
The right winner in a reserved pair can therefore be put back into
the ordinary high and low averages by conservation at size 31.
-/
namespace HeapBounds.Truncation.Concrete
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

namespace Dist

theorem constant_given {S : Type} (d : Dist S) (p : S → Bool) (hp : 0 < d.probability p)
    (f : S → ℝ) (c : ℝ) (hf : ∀ x, p x = true → f x = c) :
    (d.given p).eval f = c := by
  apply mul_right_cancel₀ hp.ne'
  rw [d.given_eval _ hp]
  change _ = c*d.eval (indicator p)
  rw [← d.mul]
  apply congrArg d.eval
  funext x
  cases h : p x
  · simp [indicator,h]
  · simp [hf x h,indicator,h]

end Dist

namespace Boundary.Marginal

theorem left_const (f : fifteen.Directed → ℝ) (c : ℝ)
    (hf : ∀ t, left31 (.inl t) = true → f t = c) :
    leftSide.eval f = c := by
  have p : 0 < law31.probability left31 := by rw [left_probability]; norm_num
  apply Dist.constant_given law31 left31 p (fun x => f (asKnown thirtyOne default31 x)) c
  intro x hx
  exact hf _ (by erw [known_left x hx]; exact hx)

theorem left_shape (t : fifteen.Directed) (h : left31 (.inl t) = true) :
    ∃ y, t = .d (code 12) y := by
  have uu_eq (x : seven.S) (he : uu x = true) : x = sevenOf 2 := by
    rcases x with w | (⟨r,s⟩|⟨p,s⟩)
    · contradiction
    · cases r <;> cases s <;> first | contradiction | rfl
    · contradiction
  rcases t with ⟨x,y⟩|⟨i,x,y⟩
  · rcases x with w | (⟨r,s⟩|⟨p,s⟩)
    · contradiction
    · change (uu r && uu s) = true at h
      obtain ⟨hr,hs⟩ := Bool.and_eq_true_iff.mp h
      rw [uu_eq r hr,uu_eq s hs]
      exact ⟨y,rfl⟩
    · contradiction
  · contradiction

theorem left_good : leftSide.eval (fun t => good (.inl t)) = 1 := by
  apply left_const
  intro t h
  obtain ⟨y,rfl⟩ := left_shape t h
  change Prob.half.combine (Prob.half.combine 1 1) (Prob.half.combine 1 1) = _
  simp [Prob.combine]

theorem left_bad : leftSide.eval (fun t => bad (.inl t)) = 0 := by
  apply left_const
  intro t h
  obtain ⟨y,rfl⟩ := left_shape t h
  rw [bad_known,RightProof.ordinary]
  change (1:ℝ)/31*Prob.half.combine (Prob.half.combine 0 0) (Prob.half.combine 0 0) = 0
  simp [Prob.combine]

theorem residual_free : residual.eval (fun x => 1-Dist.indicator right31 x) = 1 := by
  have pl : 0 < law31.probability left31 := by rw [left_probability]; norm_num
  have pr : 0 < law31.probability (Dist.remaining left31 right31) := by
    erw [Dist.complement_prob law31 _ _ separate31,left_probability,right_probability]
    norm_num
  let f := fun x : thirtyOne.S => 1-Dist.indicator right31 x
  have hl : (law31.given left31).eval f = 1 := by
    apply Dist.constant_given _ _ pl
    intro x hx
    simp [f,Dist.indicator,separate31 x hx]
  have hr : (law31.given (Dist.remaining left31 right31)).eval f = 1 := by
    apply Dist.constant_given _ _ pr
    intro x hx
    have he : right31 x = false := by
      cases e : right31 x
      · rfl
      · simp [Dist.remaining,e] at hx
    simp [f,Dist.indicator,he]
  change (Prob.ratio 2 9641 (by decide)).combine ((law31.given left31).eval f)
    ((law31.given (Dist.remaining left31 right31)).eval f) = 1
  rw [hl,hr]
  simp [Prob.combine]

def highMass (t : thirtyOne.Directed) :=
  (unsealed.vacant true t).out.probability highPrefix
def freeMass (t : thirtyOne.Directed) :=
  (unsealed.vacant true t).out.probability unreserved

theorem high_directed (x y : thirtyOne.S) :
    highMass (.d x y) = (1/63)*good x := by
  have high (z : thirtyOne.S) : Dist.indicator highPrefix (thirtyOne.dir z y) =
      Dist.indicator prefix31 z := by
    rcases z with (⟨r,s⟩|⟨i,r,s⟩)|t
    · rcases r with (⟨u,v⟩|⟨i,u,v⟩)|t
      · rcases u with (⟨w,p⟩|⟨i,w,p⟩)|t <;> rfl
      · rfl
      · rfl
    · rfl
    · rfl
  have low (z : thirtyOne.S ⊕ thirtyOne.Pending) :
      Dist.indicator highPrefix (thirtyOne.returned y z) = 0 := by
    cases z <;> rfl
  change (Prob.reciprocal 63).combine
    ((thirtyOne.high true x).out.eval fun z => Dist.indicator highPrefix (thirtyOne.dir z y))
    ((thirtyOne.low true x).out.eval fun z =>
      Dist.indicator highPrefix (thirtyOne.returned y z)) = _
  simp only [high,low,Dist.const,Prob.combine,Prob.reciprocal,mul_zero,add_zero]
  push_cast
  rfl

theorem free_directed (x y : thirtyOne.S) :
    freeMass (.d x y) = (62/63)*((1-Dist.indicator right31 y)*(1-bad x)) := by
  have low (z : thirtyOne.S ⊕ thirtyOne.Pending) :
      Dist.indicator unreserved (thirtyOne.returned y z) =
        (1-Dist.indicator right31 y)*(1-Dist.indicator excluded z) := by
    cases z with
    | inl t =>
      cases ht : right31 t <;> cases hy : right31 y <;>
        simp [Dist.indicator,Level.returned,Level.unknown,unreserved,excluded,ht,hy]
    | inr t => simp [Dist.indicator,Level.returned,unreserved,excluded]
  change (Prob.reciprocal 63).combine ((thirtyOne.high true x).out.eval fun _ => 0)
    ((thirtyOne.low true x).out.eval fun z =>
      Dist.indicator unreserved (thirtyOne.returned y z)) = _
  simp only [low,Dist.const,Dist.mul,Dist.sub,Prob.combine,Prob.reciprocal,bad,Dist.probability]
  push_cast
  ring

/-- The guard preserving branches have mark E. The other branches
produce D and therefore cannot belong to the free pool. -/
theorem guard_free (i : Bool) (x : fifteen.Directed) (o : thirtyOne.S) :
    freeMass (.e i x o) = 0 := by
  let hi := (thirtyOne.J true x).out.eval fun _ => (0:ℝ)
  let lo := (thirtyOne.K true x).out.eval fun _ => (0:ℝ)
  cases i
  · change (Prob.reciprocal 63).combine hi ((Prob.reciprocal 62).combine hi lo) = 0
    simp only [hi,lo,Dist.const,Prob.combine,mul_zero,add_zero]
  · change (Prob.reciprocal 63).combine hi
      ((Prob.reciprocal 62).combine hi ((Prob.reciprocal 31).combine hi lo)) = 0
    simp only [hi,lo,Dist.const,Prob.combine,mul_zero,add_zero]

theorem guard_A (y : fifteen.S) (o : thirtyOne.S) :
    highMass (.e false (.d (code 12) y) o) = 0 := by
  let hi := (thirtyOne.J true (.d (code 12) y)).out.eval fun _ => (0:ℝ)
  let lo := (fifteen.low true (code 12)).out.eval fun z =>
    Dist.indicator highPrefix (thirtyOne.dir (fifteen.returned y z) o)
  change (Prob.reciprocal 63).combine hi ((Prob.reciprocal 62).combine hi lo) = 0
  have h (z : fifteen.S ⊕ fifteen.Pending) :
      Dist.indicator highPrefix (thirtyOne.dir (fifteen.returned y z) o) = 0 := by
    cases z <;> rfl
  simp only [hi,lo,h,Dist.const,Prob.combine,mul_zero,add_zero]

theorem guard_B (r : fifteen.Directed) (y : fifteen.S) :
    highMass (.e true r (.inl (.d (code 12) y))) = 0 := by
  let hi := (thirtyOne.J true r).out.eval fun _ => (0:ℝ)
  let lo := (thirtyOne.K true r).out.eval fun _ => (0:ℝ)
  change (Prob.reciprocal 63).combine hi
    ((Prob.reciprocal 62).combine hi ((Prob.reciprocal 31).combine hi lo)) = 0
  simp only [hi,lo,Dist.const,Prob.combine,mul_zero,add_zero]

theorem selected_high (l r : fifteen.Directed) (h : left31 (.inl l) = true) :
    (selected (l,r)).probability highPrefix = (1/2)*((1/63)*good (.inl r)) := by
  obtain ⟨y,rfl⟩ := left_shape l h
  let w : fifteen.Directed := .d (code 12) y
  change Prob.half.combine ((Prob.ratio 30 61 (by decide)).combine
      (highMass (.e false w (.inl r))) (highMass (.e true r (.inl w))))
    (highMass (.d (.inl r) (.inl w))) = _
  simp only [w,guard_A,guard_B,high_directed,Prob.half,Prob.reciprocal,Prob.combine]
  push_cast
  ring

theorem selected_free (l r : fifteen.Directed) (h : left31 (.inl l) = true) :
    (selected (l,r)).probability unreserved = (1/2)*((62/63)*(1-bad (.inl r))) := by
  change Prob.half.combine ((Prob.ratio 30 61 (by decide)).combine
      (freeMass (.e false l (.inl r))) (freeMass (.e true r (.inl l))))
    (freeMass (.d (.inl r) (.inl l))) = _
  have e : Dist.indicator right31 (.inl l) = 0 := by simp [Dist.indicator,separate31 _ h]
  simp only [guard_free,free_directed,Prob.half,Prob.reciprocal,Prob.combine]
  erw [e]
  push_cast
  ring

theorem selected_high_mean :
    leftSide.eval (fun l => rightSide.eval fun r =>
      (selected (l,r)).probability highPrefix) =
      (1/2)*((1/63)*rightSide.eval (fun r => good (.inl r))) := by
  apply left_const
  intro l hl
  have h (r : thirtyOne.Known) := selected_high l r hl
  simp only [h,Dist.mul]

theorem selected_free_mean :
    leftSide.eval (fun l => rightSide.eval fun r =>
      (selected (l,r)).probability unreserved) =
      (1/2)*((62/63)*(1-rightSide.eval (fun r => bad (.inl r)))) := by
  apply left_const
  intro l hl
  have h (r : thirtyOne.Known) := selected_free l r hl
  simp only [h,Dist.mul,Dist.sub,Dist.const]

theorem residual_high_mean :
    residual.eval (fun x => residual.eval fun y => highMass (.d x y)) =
      (1/63)*residual.eval good := by
  simp only [high_directed,Dist.const,Dist.mul]

theorem residual_free_mean :
    residual.eval (fun x => residual.eval fun y => freeMass (.d x y)) =
      (62/63)*(1-residual.eval bad) := by
  have e (x : thirtyOne.S) :
      residual.eval (fun y => freeMass (.d x y)) = (62/63)*(1-bad x) := by
    simp only [free_directed,mul_comm _ (1-bad x),Dist.mul,residual_free,mul_one]
  simp only [e,Dist.mul,Dist.sub,Dist.const]

theorem high_identity : law63.probability highPrefix =
    (1/63)*(law31.eval good-2/315) := by
  change (Prob.ratio 4 315 (by decide)).combine
    (leftSide.eval (fun l => rightSide.eval fun r => (selected (l,r)).probability highPrefix))
    (residual.eval (fun x => residual.eval fun y => highMass (.d x y))) = _
  rw [selected_high_mean,residual_high_mean,conserve,left_good]
  simp only [Prob.combine,Prob.ratio]
  push_cast
  ring

theorem free_identity : law63.probability unreserved =
    (62/63)*(313/315-law31.eval bad) := by
  change (Prob.ratio 4 315 (by decide)).combine
    (leftSide.eval (fun l => rightSide.eval fun r => (selected (l,r)).probability unreserved))
    (residual.eval (fun x => residual.eval fun y => freeMass (.d x y))) = _
  rw [selected_free_mean,residual_free_mean,conserve,left_bad]
  simp only [Prob.combine,Prob.ratio]
  push_cast
  ring

end Boundary.Marginal

namespace Boundary

theorem unreserved_probability : law63.probability unreserved = 198292/205065 := by
  rw [Marginal.free_identity,Marginal.bad_eval]
  norm_num

theorem highPrefix_probability : law63.probability highPrefix = 379/29295 := by
  rw [Marginal.high_identity,Marginal.good_eval]
  norm_num

theorem inventory_t_y :
    law63.probability unreserved = Pricing.t ∧ law63.probability highPrefix = Pricing.y :=
  ⟨unreserved_probability,highPrefix_probability⟩

end Boundary
end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.Boundary.inventory_t_y

