import HeapBounds.Marginal31

/-!
# The seven-state chart for prefix and exclusion probabilities

The low chart includes a zero for a pending triple. Its contribution
to a direction test stays zero on the following high call. The
untouched seven is averaged in only at the next higher level.
-/
namespace HeapBounds.Truncation.Concrete.Boundary.Marginal
open Inventory.Lower.ThirtyOne
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

def un (x y : triple.S) : seven.S := triple.unknown x y
def di (x y : triple.S) : seven.S := triple.dir x y

theorem s0 : sevenOf 0 = di d u := rfl
theorem s1 : sevenOf 1 = di d d := rfl
theorem s2 : sevenOf 2 = un u u := rfl
theorem s3 : sevenOf 3 = un u d := rfl
theorem s4 (i : ℕ) : sevenOf (i+4) = un d d := rfl

variable (a b : ℝ)

def mark (i : ℕ) := a + b*((1/31)*known i)

def leafRate (x : triple.S) : ℝ :=
  match x with
  | .inl _ => 1
  | .inr _ => 0

theorem direct7 (x y : triple.S) :
    q7 a b (di x y) = a*1+b*((1/31)*leafRate x) := by
  cases x <;> rfl

theorem plain7 (x y : triple.S) :
    q7 a b (un x y) =
      a*Prob.half.combine 1 1+b*((1/31)*Prob.half.combine (leafRate x) (leafRate y)) := by
  cases x <;> cases y <;> rfl

theorem wait7 (x : triple.Pending) (y : triple.S) :
    q7 a b (.inr (.q x y)) = 0 := by
  change a*0+b*((1/31)*0) = 0
  ring

theorem chart (i : ℕ) : q7 a b (sevenOf i) = mark a b i := by
  unfold q7
  rw [RightProof.seven_chart]
  have h : (seven.high true (sevenOf i)).out.probability triple.isD = 1 := by
    rcases i with _|(_|(_|(_|i)))
    · rfl
    · rfl
    all_goals
      change Prob.half.combine 1 1 = _
      simp [Prob.combine]
  rw [h,mul_one,mark]

theorem rise_plain (x y : triple.S) :
    j7 a b true (un x y) = q7 a b (un x y) := by
  have h : j7 a b true (un x y) =
      Prob.half.combine (q7 a b (di x y)) (q7 a b (di y x)) := by
    cases x <;> cases y <;> rfl
  rw [h,direct7,direct7,plain7]
  unfold Prob.combine
  ring

theorem rise (i : ℕ) :
    j7 a b true (sevenOf i) = mark a b i := by
  rw [← chart]
  rcases i with _|(_|(_|(_|i)))
  · rfl
  · rfl
  all_goals exact rise_plain a b _ _

def afterLow (i : ℕ) :=
  let dirKnown := a+b/31
  let lo := a+b/31*(1/6)
  let hi := a+b/31*(2/3)
  if i = 0 then (dirKnown+6*lo)/7
  else if i = 2 then a/7
  else if i = 3 then (mark a b 3+3*lo)/7
  else (dirKnown+6*hi)/7

def down (x y : triple.S) := (triple.orderedL true x y).out.eval (q7 a b)

theorem dd (y : triple.S) : down a b d y =
    (Prob.reciprocal 7).combine (q7 a b (di d y))
      ((Prob.reciprocal 3).combine (q7 a b (un d y))
        (q7 a b (un u y))) := rfl

theorem du (y : triple.S) : down a b u y =
    (Prob.reciprocal 7).combine (q7 a b (di u y)) 0 := by
  rw [← wait7 a b () y]
  rfl

theorem regularLow (x y : triple.S) (z : seven.S) :
    k7 a b true (di x y) z = (down a b x y + q7 a b z)/2 := by
  let p : Dist seven.S := (triple.orderedL true x y).out
  change p.eval (fun w => q15 a b (seven.unknown w z)) = _
  have h (w : seven.S) := q15_plain a b w z
  simp only [h,div_eq_inv_mul,Dist.mul,Dist.add,Dist.const]
  rfl

theorem fairLow (x y : triple.S) (z : seven.S) :
    k7 a b true (un x y) z =
      Prob.half.combine ((down a b x y + q7 a b z)/2) ((down a b y x + q7 a b z)/2) := by
  rw [← regularLow,← regularLow]
  rfl

theorem fall (i : ℕ) (z : seven.S) :
    k7 a b true (sevenOf i) z = (afterLow a b i + q7 a b z)/2 := by
  rcases i with _|(_|(_|(_|i))) <;>
    (first | rw [s0] | rw [s1] | rw [s2] | rw [s3] | rw [s4]) <;>
    simp only [regularLow,fairLow,dd,du,direct7,plain7] <;>
    norm_num [afterLow,mark,known,Prob.half,Prob.combine,Prob.reciprocal,leafRate,d,u] <;>
    ring

theorem delay_rise (i : ℕ) :
    j7 a b (doDelay i) (sevenOf i) = mark a b i := by
  rw [← rise]
  rcases i with _|(_|(_|(_|i))) <;> rfl

theorem delay_fall (i : ℕ) (z : seven.S) :
    k7 a b (doDelay i) (sevenOf i) z = (afterLow a b i + q7 a b z)/2 := by
  rw [← fall]
  rcases i with _|(_|(_|(_|i))) <;> rfl

def extra (i j : ℕ) :=
  (1/31)*mark a b i +
  (15/31)*((1/15)*mark a b i+(14/15)*((afterLow a b i + mark a b j)/2))

theorem offset_eq (i j : ℕ) : offset a b (sevenOf i) (sevenOf j) = extra a b i j := by
  rw [offset,rise,fall,chart,extra]

theorem second_swap (i : ℕ) :
    offset a b (sevenOf i) (un d u) = offset a b (sevenOf i) (sevenOf 3) := by
  rw [offset,offset,fall,fall]
  simp only [s3,plain7,Prob.half,Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem first_swap (z : seven.S) :
    offset a b (un d u) z = offset a b (sevenOf 3) z := by
  simp only [offset,s3,rise_plain,fairLow,plain7,Prob.half,Prob.combine,Prob.reciprocal]
  push_cast
  ring

def fairExtra (i j : ℕ) := (extra a b i j + extra a b j i)/2

theorem closed_pair (i j : ℕ) (s : fifteen.S) :
    fill a b (.d (seven.unknown (sevenOf i) (sevenOf j)) s) =
      fairExtra a b i j + (15/31)*q15 a b s := by
  rw [fill_plain,offset_eq,offset_eq,fairExtra]

theorem open_pair (i j : ℕ) (s : fifteen.S) :
    fill a b (.d (seven.dir (sevenOf i) (sevenOf j)) s) =
      extra a b i j + (15/31)*q15 a b s := by
  rw [fill_dir,offset_eq]

def afterTlow := (fairExtra a b 0 2 + 2*fairExtra a b 3 2 + 4*fairExtra a b 2 2)/7
def afterThigh :=
  (2/31)*b*(2/31) + (29/31)*((afterLow a b 0 + mark a b 2)/2)

theorem onT_formula (o : fifteen.S) :
    (onT o).eval (value a b) =
      (1/30)*afterThigh a b + (29/30)*(afterTlow a b + (15/31)*q15 a b o) := by
  let f := fun x => fill a b (.d x o)
  let g := fun x => fill a b (.e false x o)
  let h := (Prob.reciprocal 7).combine (f (seven.unknown (sevenOf 0) (sevenOf 2)))
    ((Prob.reciprocal 3).combine (f (seven.unknown (un d u) (sevenOf 2)))
      (f (seven.unknown (sevenOf 2) (sevenOf 2))))
  change (Prob.reciprocal 30).combine ((fifteen.J false held).out.eval g)
    (Prob.half.combine h h) = _
  have top : (fifteen.J false held).out.eval g = afterThigh a b := by
    rw [reaches_first]
    change fill a b (.e false (.d (sevenOf 0) (sevenOf 2)) o) = _
    rw [fill_A,post_eq,RightProof.seven_chart,fall,chart]
    norm_num [afterThigh,known]
  rw [top]
  simp only [h,f,fill_plain,first_swap,second_swap,offset_eq,Prob.half,Prob.combine,
    Prob.reciprocal,afterTlow,fairExtra]
  push_cast
  ring

def openValue (i j : ℕ) (c q : ℝ) :=
  (1/30)*((2/31)*b*(2/31)*nextKnown i + (29/31)*q) +
    (29/30)*(c+(15/31)*((1/15)*mark a b i+(14/15)*((afterLow a b i + mark a b j)/2)))

theorem open_eq (i j : ℕ) (o : fifteen.S) (ho : RightProof.hit o = false) (c : ℝ)
    (hc : ∀ s, fill a b (.d o s) = c + (15/31)*q15 a b s) :
    (onU (.d (sevenOf i) (sevenOf j)) o (doDelay i)).eval (value a b) =
      openValue a b i j c (q15 a b o) := by
  rw [onU_eval a b _ _ _ _ ho c hc,delay_rise,delay_fall,chart,post7,RightProof.post]
  rfl

def orient (j k : ℕ) :=
  if j = 2 then openValue a b 2 2 (extra a b 2 k) (mark a b 2)
  else openValue a b j k (extra a b 2 2) (mark a b 2)

theorem orient_eq (j k : ℕ) : (orientation j k).eval (value a b) = orient a b j k := by
  unfold orientation orient
  dsimp only
  by_cases h : j = 2
  · subst j
    rw [ite_eq_left rfl,ite_eq_left rfl]
    have e := open_eq a b 2 2 (seven.dir (sevenOf 2) (sevenOf k)) rfl _
      (open_pair a b 2 k)
    rw [q15_dir,chart] at e
    exact e
  · have dly : doDelay j = (j == 3) := by simp [doDelay,h]
    rw [ite_eq_right h,ite_eq_right h,← dly]
    have e := open_eq a b j k (seven.dir (sevenOf 2) (sevenOf 2)) rfl _
      (open_pair a b 2 2)
    rw [q15_dir,chart] at e
    exact e

def skipValue := openValue a b 2 2 (fairExtra a b 3 3) (mark a b 3)

theorem skip_eq : (onU held (code 18) true).eval (value a b) = skipValue a b := by
  have e := open_eq a b 2 2 (seven.unknown (sevenOf 3) (sevenOf 3)) rfl _
    (closed_pair a b 3 3)
  rw [q15_plain,chart,show (mark a b 3+mark a b 3)/2 = mark a b 3 by ring] at e
  exact e

def initial (i : ℕ) :=
  if i < 25 then (mark a b (i%25/5)+mark a b (i%5))/2 else mark a b (i%25/5)

theorem initial_eq (i : ℕ) : q15 a b (code i) = initial a b i := by
  unfold code initial
  dsimp only
  by_cases h : i < 25
  · erw [ite_eq_left h,ite_eq_left h,q15_plain,chart,chart]
  · erw [ite_eq_right h,ite_eq_right h,q15_dir,chart]

def rate (c : ℕ) :=
  let i := c%25/5
  let j := c%5
  let u := if c = 18 then skipValue a b else if c < 25 then
    (orient a b i j+orient a b j i)/2 else orient a b i j
  (14/29)*((1/30)*afterThigh a b + (29/30)*(afterTlow a b + (15/31)*initial a b c)) +
    (15/29)*u

theorem rate_eq (c : ℕ) : (heldOutput c).eval (value a b) = rate a b c := by
  unfold heldOutput rate
  dsimp only
  simp only [Dist.mix,Prob.combine,Prob.half,Prob.reciprocal,Prob.ratio,onT_formula,initial_eq]
  push_cast
  by_cases h : c = 18
  · subst c
    rw [ite_eq_left rfl,ite_eq_left rfl,skip_eq]
    ring
  · rw [ite_eq_right h,ite_eq_right h]
    split
    · simp only [orient_eq]
      ring
    · rw [orient_eq]
      ring

def pairRate (i j : ℕ) :=
  (fairExtra a b (i/5) (i%5) + fairExtra a b (j/5) (j%5) +
    (15/31)*(initial a b i + initial a b j))/2

theorem fill_small (i : ℕ) (h : i < 25) (o : fifteen.S) :
    fill a b (.d (code i) o) =
      fairExtra a b (i/5) (i%5) + (15/31)*q15 a b o := by
  unfold code
  dsimp only
  erw [ite_eq_left h,Nat.mod_eq_of_lt h,closed_pair]

theorem pair_eq (i j : ℕ) (hi : i < 25) (hj : j < 25) :
    (normalPair i j).eval (value a b) = pairRate a b i j := by
  change Prob.half.combine (fill a b (.d (code i) (code j)))
    (fill a b (.d (code j) (code i))) = _
  rw [fill_small _ _ _ hi,fill_small _ _ _ hj,initial_eq,initial_eq]
  simp only [Prob.half,Prob.reciprocal,Prob.combine,pairRate]
  push_cast
  ring

def tally := combine (rate a b) (pairRate a b 13 18) (pairRate a b 13 13)

theorem tally_eq : law31.eval (value a b) = tally a b := by
  rw [law31_eval,tally,funext (rate_eq a b),pair_eq _ _ _ _ (by decide) (by decide),
    pair_eq _ _ _ _ (by decide) (by decide)]

end
end HeapBounds.Truncation.Concrete.Boundary.Marginal

