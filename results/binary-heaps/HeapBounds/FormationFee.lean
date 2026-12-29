import HeapBounds.Conserve31

/-!
# Comparison charges on the same paths as the 31-key output

The first call fills the open fifteen. The second call puts a
fresh key into the vacant root of the 31-key group. In particular
the price of the second call depends on the first output.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Paid
open Inventory.Lower.ThirtyOne
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def vacant (x : fifteen.Directed) := thirtyOne.vacant true x

def tStep (o : fifteen.S) : Step thirtyOne.S 14 :=
  Step.mix (Prob.reciprocal 30)
    ((fifteen.J false held).bind fun x => vacant (.e false x o))
    ((fifteen.K false held).bind fun x => vacant (.d x o))

def uStep (a : fifteen.Known) (o : fifteen.S) (delay : Bool) : Step thirtyOne.S 15 :=
  let hi := (fifteen.J delay a).tests 1
  let lo := (fifteen.K delay a).lift (w := 7) (by decide)
  Step.mix (Prob.reciprocal 30)
    (hi.bind fun x => vacant (.e true x o))
    (Step.mix (Prob.reciprocal 15)
      (hi.bind fun x => vacant (.d o (.inl x)))
      (lo.bind fun x => vacant (.d o x)))

def orient (j k : ℕ) : Step thirtyOne.S 15 :=
  let v : seven.Directed := .d (sevenOf j) (sevenOf k)
  if j = 2 then uStep held (.inl v) true else uStep v (.inl held) (j == 3)

def alt (c : ℕ) : Step thirtyOne.S 15 :=
  let i := c%25/5
  let j := c%5
  if c = 18 then uStep held (code c) true
  else if c < 25 then Step.mix Prob.half (orient i j) (orient j i)
  else orient i j

def initial (c : ℕ) : ℝ :=
  1 - 1/58 + (if 25 ≤ c then 0 else if c = 18 then 0 else 15/29)

def charged (c : ℕ) : Step thirtyOne.S 17 :=
  (Step.mix (Prob.ratio 14 29 (by decide)) ((tStep (code c)).lift (by decide))
    (alt c)).pay (u := 2) (initial c) (by unfold initial; split_ifs <;> norm_num)

def pair (i j : ℕ) : Step thirtyOne.S 17 :=
  ((Step.mix Prob.half (vacant (.d (code i) (code j)))
    (vacant (.d (code j) (code i)))).tests 1).lift (by decide)

def next : Token → Step thirtyOne.S 17
  | .held c => charged c
  | .mixed => pair 13 18
  | .same => pair 13 13

def formation := Step.sample token next

theorem orient_out (i j : ℕ) : (orient i j).out = orientation i j := by
  unfold orient orientation
  dsimp only
  split <;> rfl

theorem charged_out (c : ℕ) : (charged c).out = heldOutput c := by
  change Dist.mix _ (onT (code c)) (alt c).out = _
  unfold heldOutput alt
  dsimp only
  split
  · rfl
  · split
    · simp only [Step.mix,orient_out]
    · rw [orient_out]

theorem same_output : formation.out = law31 := by
  have h : (fun t => (next t).out) = output := by
    funext t
    cases t with
    | held c => exact charged_out c
    | mixed | same => rfl
  exact congrArg token.bind h

def H (b : Bool) (x : seven.S) := (seven.high b x).fee
def L (b : Bool) (x : seven.S) := (seven.low b x).fee
def direct (x : fifteen.S) := (vacant (.d x (code 0))).fee
def guard (b : Bool) (x : seven.S) :=
  (vacant (.e b (.d x (sevenOf 2)) (code 0))).fee

theorem plain (x y : fifteen.S) : (vacant (.d x y)).fee = direct x := rfl

theorem open_guard (b : Bool) (x y : seven.S) (o : fifteen.S) :
    (vacant (.e b (.d x y) o)).fee = guard b x := by cases b <;> rfl

theorem dir (x y : seven.S) :
    direct (seven.dir x y) =
      (H true x + 1)/31 + (30/31)*((H true x + 1)/15 + (14/15)*L true x) := by
  change (Prob.reciprocal 31).combine (H true x + (1:ℕ))
    ((Prob.reciprocal 15).combine (H true x + (1:ℕ)) (L true x)) = _
  simp only [Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem plainU (x y : seven.S) :
    direct (seven.unknown x y) =
      1 + (direct (seven.dir x y) + direct (seven.dir y x))/2 := by
  change (Prob.reciprocal 31).combine
    (Prob.half.combine (H true x + (2:ℕ)) (H true y + (2:ℕ)))
    (Prob.half.combine
      ((Prob.reciprocal 15).combine (H true x + (1:ℕ)) (L true x))
      ((Prob.reciprocal 15).combine (H true y + (1:ℕ)) (L true y)) + (1:ℕ)) = _
  rw [dir,dir]
  simp only [Prob.combine,Prob.half,Prob.reciprocal]
  push_cast
  ring

theorem guard_fee (b : Bool) (x : seven.S) :
    guard b x =
      (2/31)*(H true x + 1 + if b then 1 else 0) +
      (29/31)*(if b then (H true x + 1)/15 + (14/15)*L true x else L true x) := by
  cases b
  · change (Prob.reciprocal 31).combine (H true x + (1:ℕ))
      ((Prob.reciprocal 30).combine (H true x + (1:ℕ)) (L true x)) = _
    norm_num [Prob.combine,Prob.reciprocal]
    ring
  · change (Prob.reciprocal 31).combine (H true x + (2:ℕ))
      ((Prob.reciprocal 30).combine (H true x + (2:ℕ))
        ((Prob.reciprocal 15).combine (H true x + (1:ℕ)) (L true x))) = _
    norm_num [Prob.combine,Prob.reciprocal]
    ring


def triH (b : Bool) (x : triple.S) := (triple.high b x).fee
def triL (b : Bool) (x : triple.S) := (triple.low b x).fee
def triPaid (b : Bool) (x : triple.S) := (Prob.reciprocal 7).combine (triH b x + 1) (triL b x)

theorem tri (b : Bool) :
    triH b d = 2 ∧ triL b d = 4/3 ∧ triH b u = (if b then 2 else 3) ∧
      triL b u = (if b then 3/2 else 7/3) := by
  have hd : triL b d = 4/3 := by
    change (Prob.reciprocal 3).combine (0+(1:ℕ)+(1:ℕ)) (0+(1:ℕ)) = _
    norm_num [Prob.reciprocal,Prob.combine]
  have hh : triH b d = 2 := by
    change (0:ℝ) + (1:ℕ) + (1:ℕ) = 2
    norm_num
  refine ⟨hh,hd,?_,?_⟩
  · cases b
    · change (0:ℝ) + (3:ℕ) = _
      norm_num
    · change (0:ℝ) + (2:ℕ) = _
      norm_num
  · cases b
    · change (Prob.reciprocal 3).combine (0+(3:ℕ)) (0+(2:ℕ)) = _
      norm_num [Prob.reciprocal,Prob.combine]
    · change (0:ℝ) + 3/2 = _
      norm_num

theorem directed7 (b : Bool) (a c : triple.S) :
    H b (triple.dir a c) = triH b a + 1 ∧ L b (triple.dir a c) = triPaid b a := by
  change triH b a + (1:ℕ) = _ ∧
    (Prob.reciprocal 7).combine (triH b a + (1:ℕ)) (triL b a) = _
  norm_num [triPaid]

theorem unknown7 (b : Bool) (a c : triple.S) :
    H b (triple.unknown a c) = Prob.half.combine (triH b a + 2) (triH b c + 2) ∧
    L b (triple.unknown a c) = Prob.half.combine (triPaid b a) (triPaid b c) + 1 := by
  change Prob.half.combine (triH b a + (2:ℕ)) (triH b c + (2:ℕ)) = _ ∧
    Prob.half.combine
      ((Prob.reciprocal 7).combine (triH b a + (1:ℕ)) (triL b a))
      ((Prob.reciprocal 7).combine (triH b c + (1:ℕ)) (triL b c)) + (1:ℕ) = _
  norm_num [triPaid]

theorem visit7 (b : Bool) (i : ℕ) :
    H b (sevenOf i) = high (expose i) (known i) b ∧
    L b (sevenOf i) = low (expose i) (known i) b := by
  have edge (a c : triple.S) (h : a = d) :
      H b (triple.dir a c) = high 0 1 b ∧ L b (triple.dir a c) = low 0 1 b := by
    subst a
    rw [(directed7 _ _ _).1,(directed7 _ _ _).2,triPaid,(tri _).1,(tri _).2.1]
    cases b <;> norm_num [Prob.combine,Prob.reciprocal,high,low]
  rcases i with _|(_|(_|(_|i)))
  · exact edge d u rfl
  · exact edge d d rfl
  · change H b (triple.unknown u u) = high 1 0 b ∧ L b (triple.unknown u u) = low 1 0 b
    rw [(unknown7 _ _ _).1,(unknown7 _ _ _).2,triPaid,(tri _).2.2.1,(tri _).2.2.2]
    cases b <;> norm_num [Prob.combine,Prob.half,Prob.reciprocal,high,low]
  · change H b (triple.unknown u d) = high 1 (1/2) b ∧ L b (triple.unknown u d) = low 1 (1/2) b
    rw [(unknown7 _ _ _).1,(unknown7 _ _ _).2,triPaid,triPaid,(tri _).1,(tri _).2.1,
      (tri _).2.2.1,(tri _).2.2.2]
    cases b <;> norm_num [Prob.combine,Prob.half,Prob.reciprocal,high,low]
  · have h : known (i+4) = 1 := by unfold known; split_ifs <;> first | omega | rfl
    have e : expose (i+4) = 1 := ite_eq_right (by omega)
    rw [h,e]
    change H b (triple.unknown d d) = _ ∧ L b (triple.unknown d d) = _
    rw [(unknown7 _ _ _).1,(unknown7 _ _ _).2,triPaid,(tri _).1,(tri _).2.1]
    cases b <;> norm_num [Prob.combine,Prob.half,Prob.reciprocal,high,low]

theorem direct_code (i j : ℕ) :
    direct (seven.dir (sevenOf i) (sevenOf j)) = directed (expose i) (known i) 0 := by
  rw [dir,(visit7 _ _).1,(visit7 _ _).2,directed]
  ring

theorem gD (b : Bool) (y : triple.S) :
    guard b (triple.dir d y) = guarded b 1 := by
  erw [guard_fee,(directed7 _ _ _).1,(directed7 _ _ _).2,triPaid,(tri _).1,(tri _).2.1]
  cases b <;> norm_num [Prob.combine,Prob.reciprocal,guarded,high,low]

theorem gU (b : Bool) (y : triple.S) :
    guard b (triple.dir u y) = guarded b 0 := by
  erw [guard_fee,(directed7 _ _ _).1,(directed7 _ _ _).2,triPaid,
    (tri _).2.2.1,(tri _).2.2.2]
  cases b <;> norm_num [Prob.combine,Prob.reciprocal,guarded,high,low]

theorem eqAvg (t : ℝ) : Prob.half.combine t t = t := by
  unfold Prob.combine
  ring

theorem post_guard (b delay : Bool) (i : ℕ) :
    (seven.high delay (sevenOf i)).out.eval (guard b) =
      guarded b (if delay then known i else 1) := by
  rcases i with _|(_|(_|(_|i)))
  · change guard b (triple.dir d u) = _
    rw [gD]
    cases delay <;> rfl
  · change guard b (triple.dir d d) = _
    rw [gD]
    cases delay <;> rfl
  · cases delay
    · change Prob.half.combine (guard b (triple.dir d u)) (guard b (triple.dir d u)) = _
      rw [eqAvg,gD]
      rfl
    · change Prob.half.combine (guard b (triple.dir u u)) (guard b (triple.dir u u)) = _
      rw [eqAvg,gU]
      rfl
  · cases delay
    · change Prob.half.combine (guard b (triple.dir d d)) (guard b (triple.dir d u)) = _
      rw [gD,gD,eqAvg]
      rfl
    · change Prob.half.combine (guard b (triple.dir u d)) (guard b (triple.dir d u)) = _
      rw [gU,gD]
      cases b <;> norm_num [Prob.combine,Prob.half,Prob.reciprocal,guarded,high,low,known]
  · have h : known (i+4) = 1 := by unfold known; split_ifs <;> first | omega | rfl
    rw [h,ite_self]
    change Prob.half.combine (guard b (triple.dir d d)) (guard b (triple.dir d d)) = _
    rw [eqAvg,gD]

end
end HeapBounds.Truncation.Concrete.Boundary.Paid

#print axioms HeapBounds.Truncation.Concrete.Boundary.Paid.same_output
#print axioms HeapBounds.Truncation.Concrete.Boundary.Paid.post_guard
