import HeapBounds.Initial

/-!
# Prices for the first two insertions into a held block

The reduction retains the probability of needing a direction test and
the probability that the next selected triple has known leaves. The two
coordinates can be correlated, since the expressions below are affine.
The prices concern formation only, excluding completion and later visits.
-/
namespace HeapBounds.Inventory.Lower.ThirtyOne
open Fifteen Fifteen.Allocation
noncomputable section

/-- Probability of a known leaf direction on the selected path in
seven-key types Ddu, Ddd, Uuu, Uud, Udd. -/
def known (j : ℕ) : ℝ :=
  if j < 2 then 1 else if j = 2 then 0 else if j = 3 then 1/2 else 1

def expose (j : ℕ) : ℝ := if j < 2 then 0 else 1

/-- A high return incurs two leaf tests, then the seven-root test.
The low case incurs the seven-root test only on the 1/7 event. -/
def high (u d : ℝ) (delay : Bool) : ℝ :=
  u + 1 + 2 + if delay then 0 else 1-d

def low (u d : ℝ) (delay : Bool) : ℝ :=
  u + (3 + if delay then 0 else 1-d)/7 +
  (6/7)*(d*(4/3)+(1-d)*(if delay then 3/2 else 7/3))

/-- Expected price after the two roots of fifteens have been compared.
A high visit has probability 1/31. A low visit continues high with
probability 1/15. The vacant root needs no final comparison. -/
def directed (u d v : ℝ) : ℝ :=
  let hi := v + high u d true + 1
  let lo := v + (high u d true + 1)/15 + (14/15) * low u d true
  (hi + 30*lo)/31

theorem directed_eq (u d v : ℝ) :
    directed u d v = v + (3/31)*(high u d true + 1) + (28/31)*low u d true := by
  unfold directed
  ring

/-- A guard has the open side above the other group in A and below
it in B. The subtraction of 1/31 is the vacant-root correction. -/
def guarded (b : Bool) (d : ℝ) : ℝ :=
  let q : ℝ := if b then 1/15 else 0
  let hi := high 0 d true
  (29/31)*((1-q)*low 0 d true + q*(hi+1)) +
    (2/31)*(hi + 3/2 + if b then 1 else 0) - 1/31

/-- When t wins and x is below t, the touched Uuu seven becomes
Ddu, Uud, Uuu with probabilities 1/7, 2/7, 4/7. The untouched
seven is Uuu. The next selection is uniform between them. -/
def belowExposure : ℝ := ((2+4)/7+1)/2
def belowKnown : ℝ := (1/7+(2/7)*(1/2))/2

theorem below_prices :
    directed belowExposure belowKnown 1 =
      ((directed 0 1 1 + 2*directed 1 (1/2) 1 + 4*directed 1 0 1)/7 +
        directed 1 0 1)/2 ∧ belowExposure = 13/14 ∧ belowKnown = 1/7 := by
  norm_num [directed,high,low,belowExposure,belowKnown]

def tWins : ℝ :=
  (14/29)*((29/30)*(low 1 0 false + directed belowExposure belowKnown 1) +
    (1/30)*(high 1 0 false + guarded false 1))

/-- If the winner in V is type 2, open T. Both have the same
winning type then. For code 18 keep V unexposed and open T as well. -/
def opened (skip : Bool) (j : ℕ) : ℕ := if skip then 2 else j

def doDelay (i : ℕ) : Bool := i == 2 || i == 3

def nextKnown (i : ℕ) : ℝ := if doDelay i then known i else 1

def closedPrice (skip : Bool) : ℝ :=
  if skip then directed 1 (1/2) 1 else directed 1 0 0

/-- The three masses include the probability of this root win. -/
def uWins (skip : Bool) (j : ℕ) : ℝ :=
  let i := opened skip j
  let lo := low (expose i) (known i) (doDelay i)
  let hi := high (expose i) (known i) (doDelay i)
  (14/30)*(lo + closedPrice skip) + (1/30)*(hi + 1 + closedPrice skip) +
    (15/(29*30))*(hi + 1 + guarded true (nextKnown i))

/-- Use the recorded winner for D, skip for U33, or expose the direction
and average over the two possibilities. -/
def inspect (cost : ℝ) (F : Bool → ℕ → ℝ) (c : ℕ) : ℝ :=
  if 25 ≤ c then F false ((c-25)/5)
  else if c = 18 then F true 2
  else (15/29)*cost + (F false (c/5)+F false (c%5))/2

def fee (c : ℕ) : ℝ := 1 - 1/58 + tWins + inspect 1 uWins c

/-- The only left prefix comes from the lower guard outcome in A.
The active Ddu seven must produce Uuu, with probability (6/7)(2/3). -/
def left (_ : ℕ) : ℝ := (14/29)*(1/30)*(29/31)*(6/7)*(2/3)

/-- An ordinary high visit produces the right prefix precisely for a
selected triple with known leaves. In B the lower outcomes start with
the untouched fifteen, which never has the right prefix in this branch. -/
def rightU (skip : Bool) (j : ℕ) : ℝ :=
  (14/30+1/30)*(if skip then 1/2 else 0)/31 +
    (15/(29*30))*(2/31)*nextKnown (opened skip j)

def right (c : ℕ) : ℝ :=
  (14/29)*((29/30)*belowKnown/31 + (1/30)*(2/31)) + inspect 0 rightU c

def p13 : ℝ := (known 2 + known 3)/2
def p18 : ℝ := known 3
def ordinaryFee (p q : ℝ) : ℝ := 1+(directed 1 p 1 + directed 1 q 1)/2
def ordinaryRight (p q : ℝ) : ℝ := (p+q)/(2*31)

/-- The limiting charge per 31-key group once the ready counts are known. -/
def combine (f : ℕ → ℝ) (mixed same : ℝ) :=
  rate15 f - (9998/39375)*f 13 - (8752/39375)*f 18 +
    (8752/39375)*mixed + (623/39375)*same

def build : ℝ := 304/9 + combine fee (ordinaryFee p13 p18) (ordinaryFee p13 p13)
def leftMass : ℝ := combine left 0 0
def rightMass : ℝ := combine right (ordinaryRight p13 p18) (ordinaryRight p13 p13)

theorem left_exact : leftMass = 64/9765 := by
  norm_num [leftMass,combine,ready_law,left]

set_option maxHeartbeats 2000000 in
theorem right_exact : rightMass = 2/315 := by
  norm_num [rightMass,combine,ready_law,right,rightU,belowKnown,inspect,nextKnown,doDelay,
    opened,ordinaryRight,p13,p18,known]

set_option maxHeartbeats 5000000 in
theorem build_exact : build = 8679843293/212388750 := by
  norm_num [build,combine,ready_law,fee,tWins,inspect,uWins,closedPrice,
    opened,expose,known,doDelay,nextKnown,ordinaryFee,p13,p18,
    directed,low,high,guarded,belowExposure,belowKnown]


end
end HeapBounds.Inventory.Lower.ThirtyOne
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.left_exact
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.right_exact
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.build_exact
