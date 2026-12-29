import HeapBounds.GuardLaw
import HeapBounds.Top63

/-!
# Formation prices for the two selected 31-key prefixes

Only the initial one-letter prices of the seven-key boundary are needed.
Untouched subtrees contribute zero because completion is excluded.
The two equal children of the unmarked fifteen are both represented.
Every subsequent operation is an application of Guard.cost.
-/

namespace HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw
open HeapBounds.Guard Guard.Mark Guard.Letter Guard.Law
noncomputable section

def zeroPrice : Price := fun _ => 0

def seven (u d : ℝ) : Price
  | [] => 0
  | H::_ => high u d true
  | L::_ => low u d true

/-- Price starting at a specified side. A directed or guarded visit
does not touch the other side until a subsequent letter. -/
def node (m : ℕ) (t : Mark) (i : Bool) (p : Price) : Price :=
  fun w => Local.carry m i zeroPrice w t p

theorem node_nil (m : ℕ) (t : Mark) (i : Bool) {p : Price} (h : p [] = 0) :
    node m t i p [] = 0 := by
  cases i <;> simp [node,Local.carry,cost,h,zeroPrice]

theorem dir_node (m : ℕ) (p : Price) :
    node m (D false) false p [H] = p [H] + 1 ∧
    node m (D false) false p [L] =
      (p [H] + 1)/(2*(m:ℝ)+1) + (2*m)/(2*(m:ℝ)+1)*p [L] := by
  simp [node,Local.carry,cost,transitions,Guard.ordinary,highProb,Step.emit,zeroPrice]
  constructor <;> field_simp <;> ring

theorem guard_node (m : ℕ) (i : Bool) (p : Price) :
    node m (E i) i p [H] = p [H] + 1 + bit i ∧
    node m (E i) i p [L] =
      lower m i * (((m:ℝ)*p [L] - p [H])/((m:ℝ)-1)) +
      (q m-lower m i)*p [H] + (1-q m)*(p [H]+1/2+bit i) := by
  cases i <;> simp [node,Local.carry,cost,transitions,Step.emit,zeroPrice]
  all_goals constructor <;> ring

def vacant (m : ℕ) (t : Mark) (p r : Price) :=
  cost m [L] t p r - 1/(2*(m:ℝ)+1)

theorem vacant_left (m : ℕ) (t : Mark) (p : Price) {r : Price}
    (hr : r [] = 0) (ht : t = D false ∨ t = E false) :
    vacant m t p r = node m t false p [L] - 1/(2*(m:ℝ)+1) := by
  rcases ht with rfl | rfl <;>
    simp [vacant,node,Local.carry,cost,transitions,Guard.ordinary,Step.emit,zeroPrice,hr]

theorem vacant_right (m : ℕ) (r : Price) {p : Price} (hp : p [] = 0) :
    vacant m (E true) p r = node m (E true) true r [L] - 1/(2*(m:ℝ)+1) := by
  simp [vacant,node,Local.carry,cost,transitions,Step.emit,zeroPrice,hp]

/-- The open fifteen in A has two Uuu children and still needs a
direction test. The open fifteen in B has a directed seven in front. -/
def unexposed : Price :=
  fun w => cost 7 w U (seven 1 0) (seven 1 0)

def exposed (d : ℝ) := node 7 (D false) false (seven 0 d)

theorem unexposed_prices :
    unexposed [] = 0 ∧ unexposed [H] = leftHigh ∧ unexposed [L] = leftLow := by
  norm_num [unexposed,cost,transitions,Guard.ordinary,eval_append,eval_scale,highProb,
    Step.emit,seven,leftHigh,leftLow,high,low]

theorem exposed_prices (d : ℝ) :
    exposed d [] = 0 ∧ exposed d [H] = high 0 d true + 1 ∧
    exposed d [L] = (high 0 d true + 1)/15 + (14/15)*low 0 d true := by
  unfold exposed
  rw [(dir_node _ _).1,(dir_node _ _).2,node_nil _ _ _ (show seven 0 d [] = 0 from rfl)]
  norm_num [seven]

/-- The two branches at size 31 agree with the held-pair formula.
The low price includes the root comparison until vacancy is imposed. -/
theorem guard31 (i : Bool) (d : ℝ) :
    let p := node 15 (E i) i (exposed d)
    p [H] = high 0 d true + 2 + bit i ∧
    p [L] - 1/31 = guarded i d ∧ price (p [H]) (p [L]) = guardValue i d := by
  obtain ⟨_,hh,hl⟩ := exposed_prices d
  dsimp only
  rw [(guard_node _ _ _).1,(guard_node _ _ _).2,hh,hl]
  cases i <;> refine ⟨?_,?_,?_⟩ <;> norm_num [guarded,guardValue,price,lower,q,bit] <;> ring

/-- Left prefix DUUuuUuu. -/
def left31 := node 15 (D false) false unexposed

/-- The three admissible right prefixes. -/
inductive Class | directed | guardA | guardB

def right31 : Class → Price
  | .directed => node 15 (D false) false (exposed 1)
  | .guardA => node 15 (E false) false (exposed 1)
  | .guardB => node 15 (E true) true (exposed 1)

def massA : Class → ℝ | .guardA => 1 | _ => 0
def massB : Class → ℝ | .guardB => 1 | _ => 0

theorem left_prices : left31 [] = 0 ∧ left31 [H] = leftHigh + 1 ∧
    left31 [L] = (leftHigh + 1)/31 + (30/31)*leftLow ∧
    price (left31 [H]) (left31 [L]) = leftOrd := by
  obtain ⟨hn,hh,hl⟩ := unexposed_prices
  unfold left31
  rw [node_nil _ _ _ hn,(dir_node _ _).1,(dir_node _ _).2,hh,hl]
  norm_num [price,leftOrd,leftHigh,leftLow,value15,avgDir,value7,known,expose,
    regular,phi,high,low]

theorem right_prices (j : Class) :
    right31 j [] = 0 ∧
    right31 j [H] = rightHigh 1 (massB j) ∧
    right31 j [L] = rightLow 1 (massA j) (massB j) ∧
    price (right31 j [H]) (right31 j [L]) = rightOrd 1 (massA j) (massB j) := by
  obtain ⟨hn,hh,hl⟩ := exposed_prices 1
  cases j <;> simp only [right31] <;>
    rw [node_nil _ _ _ hn] <;>
    first | rw [(dir_node _ _).1,(dir_node _ _).2,hh,hl]
          | rw [(guard_node _ _ _).1,(guard_node _ _ _).2,hh,hl]
  all_goals norm_num [massA,massB,price,rightLow,rightHigh,rightOrd,regular,phi,
    guardValue,guarded,high,low,lower,q,bit]

/-- Prices on a left win before paying for the extra test. -/
theorem control63 (j : Class) :
    vacant 31 (D false) left31 (right31 j) = leftOrd := by
  rw [vacant_left _ _ _ (right_prices j).1 (Or.inl rfl),(dir_node _ _).2,
    ← left_prices.2.2.2,price]
  push_cast
  ring

theorem branchA (j : Class) :
    vacant 31 (E false) left31 (right31 j) = fillA := by
  rw [vacant_left _ _ _ (right_prices j).1 (Or.inr rfl),(guard_node _ _ _).2,
    left_prices.2.1,left_prices.2.2.1]
  norm_num [lower,q,bit,fillA]
  ring

theorem branchB (j : Class) :
    vacant 31 (E true) left31 (right31 j) = fillB 1 (massA j) (massB j) := by
  rw [vacant_right _ _ left_prices.1,(guard_node _ _ _).2,
    (right_prices j).2.1,(right_prices j).2.2.1,fillB_eq]
  norm_num [lower,q,bit]
  ring

/-- Both branches have the same vacant-root saving as the control. -/
theorem pair63 (j : Class) :
    change 31 [L] left31 (right31 j) = correction 1 (massA j) (massB j) := by
  have u := control63 j
  have v := branchA j
  have w := branchB j
  unfold vacant at u v w
  rw [change,Regroup.guardDelta,sub_eq_iff_eq_add.mp u]
  rw [sub_eq_iff_eq_add.mp v,sub_eq_iff_eq_add.mp w]
  unfold correction
  push_cast
  ring

/-- Add the three contributions in their original, unnormalized units.
This identity also applies when any of the right classes has zero mass. -/
theorem weighted63 (r a b : ℝ) :
    (r-a-b) * change 31 [L] left31 (right31 .directed) +
      a * change 31 [L] left31 (right31 .guardA) +
      b * change 31 [L] left31 (right31 .guardB) =
      correction r a b := by
  simp only [pair63,correction,fillB_eq,massA,massB,rightLow,rightHigh,rightOrd]
  ring

theorem formation63 :
    2*build + 1 + ordinary +
      ((rightMass-aMass-bMass) * change 31 [L] left31 (right31 .directed) +
        aMass * change 31 [L] left31 (right31 .guardA) +
        bMass * change 31 [L] left31 (right31 .guardB)) = Truncation.b63 := by
  rw [weighted63]
  exact exact63

section OpenProfiles

open HeapBounds.Shuffle

/-- The relative ranks inside either group are sufficient to represent
its insertion slots. We use two disjoint lists of consecutive labels. -/
private def selected (x : ℕ) : Bool := decide (x < 15)
private def front (i : Bool) : Finset Local.Order :=
  {List.range (Local.remaining 15 i)}
private def back (i : Bool) : Finset Local.Order :=
  {List.range' 15 (if i then 14 else 15)}

private theorem front_family (i : Bool) :
    Family selected true (Local.remaining 15 i) (front i) := by
  intro w hw
  obtain rfl : w = List.range (Local.remaining 15 i) := Finset.mem_singleton.mp hw
  refine ⟨?_,List.length_range⟩
  intro x hx
  have h := List.mem_range.mp hx
  apply decide_eq_true
  unfold Local.remaining at h
  split at h <;> omega

private theorem back_family (i : Bool) :
    Family selected false (if i then 14 else 15) (back i) := by
  intro w hw
  obtain rfl : w = List.range' 15 (if i then 14 else 15) := Finset.mem_singleton.mp hw
  refine ⟨?_,by simp⟩
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_range'.mp hx
  simp [selected]

def leftVac := Local.directedBase 15 false unexposed zeroPrice
def open15 := Local.directedBase 7 false (seven 0 1) zeroPrice

def guardVac (i : Bool) (r : ℕ) (w : Guard.Word) :=
  Local.openE selected (pool (front i) (back i)) i
    (Local.carried 15 i zeroPrice open15 w) r

def rightVac : Class → ℕ → Price
  | .directed => Local.directedBase 15 false (exposed 1) zeroPrice
  | .guardA => guardVac false
  | .guardB => guardVac true

theorem left_realizes : Local.Realizes 31 left31 leftVac :=
  Local.directed_base 15 false unexposed zeroPrice

theorem exposed_realizes : Local.Realizes 15 (exposed 1) open15 :=
  Local.directed_base 7 false (seven 0 1) zeroPrice

theorem guard_realizes (i : Bool) :
    Local.Realizes 31 (node 15 (E i) i (exposed 1)) (guardVac i) :=
  Local.Realizes.guarded (k := 14) exposed_realizes (by decide) i
    (front_family i) (back_family i) (Finset.singleton_nonempty _)
    (Finset.singleton_nonempty _) zeroPrice

theorem right_realizes (j : Class) : Local.Realizes 31 (right31 j) (rightVac j) := by
  cases j with
  | directed => exact Local.directed_base 15 false (exposed 1) zeroPrice
  | guardA => exact guard_realizes false
  | guardB => exact guard_realizes true

/-- The lower conditional price in the right-hand branch, including
the two nested guard cases, is the average of the 30 losing slots. -/
theorem right_open_cost (j : Class) :
    (∑ r ∈ Finset.range 30, rightVac j (r+1) []) / 30 =
      (31 * rightLow 1 (massA j) (massB j) - rightHigh 1 (massB j)) / 30 ∧
    rightVac j 0 [] = rightHigh 1 (massB j) - 1 := by
  have eq := Local.Realizes.conditional (k := 30) (right_realizes j) []
  have hi := (right_realizes j []).2
  norm_num only [Nat.cast_ofNat, Local.high] at eq hi
  rw [(right_prices j).2.1, (right_prices j).2.2.1] at eq
  rw [(right_prices j).2.1] at hi
  constructor <;> linarith

theorem left_open_cost :
    (∑ r ∈ Finset.range 30, leftVac (r+1) []) / 30 = leftLow ∧
    leftVac 0 [] = leftHigh := by
  have eq := Local.Realizes.conditional (k := 30) left_realizes []
  have hi := (left_realizes []).2
  norm_num only [Nat.cast_ofNat,Local.high] at eq hi
  rw [left_prices.2.1,left_prices.2.2.1] at eq
  rw [left_prices.2.1] at hi
  constructor <;> linarith

def leftContinuation (j : Class) := Local.carried 31 false (right31 j) leftVac []
def rightContinuation (j : Class) := Local.carried 31 true left31 (rightVac j) []

/-- A has 29 open and 31 sibling keys after removal of the two highest
keys. The only hypotheses here are the two nonempty order families. -/
theorem shuffleA {s : Side} {A B : Finset Local.Order}
    (ha : Family s true 29 A) (hb : Family s false 31 B)
    (na : A.Nonempty) (nb : B.Nonempty) (j : Class) :
    Local.guardedLow 31 s (pool A B) false (leftContinuation j) - 1/63 = fillA := by
  have e := Local.guarded_visit (k := 30) (s := s) (by decide) false ha hb na nb
    (leftContinuation j)
  have h := left_realizes.guarded_price (by decide) false (right31 j) [] L
  rw [e]
  change Guard.Law.eval (transitions 31 (E false) L)
    (Local.pay 31 (Local.carried 31 false (right31 j) leftVac [])) - _ = _
  rw [← h]
  have r := branchA j
  norm_num only [vacant,Nat.cast_ofNat] at r
  change cost 31 [L] (E false) left31 (right31 j) - _ = _
  linarith

/-- B has 30 open and 30 sibling keys. The middle slot gets the
additional sibling comparison. -/
theorem shuffleB {s : Side} {A B : Finset Local.Order}
    (ha : Family s true 30 A) (hb : Family s false 30 B)
    (na : A.Nonempty) (nb : B.Nonempty) (j : Class) :
    Local.guardedLow 31 s (pool A B) true (rightContinuation j) - 1/63 =
      fillB 1 (massA j) (massB j) := by
  have e := Local.guarded_visit (k := 30) (s := s) (by decide) true ha hb na nb
    (rightContinuation j)
  have h := (right_realizes j).guarded_price (by decide) true left31 [] L
  rw [e]
  change Guard.Law.eval (transitions 31 (E true) L)
    (Local.pay 31 (Local.carried 31 true left31 (rightVac j) [])) - _ = _
  rw [← h]
  have r := branchB j
  norm_num only [vacant,Nat.cast_ofNat] at r
  change cost 31 [L] (E true) left31 (right31 j) - _ = _
  linarith

/-- Price change of one selected pair, conditional on a left win.
Score the ordinary and guarded visits on the same order, inserting
the extra label in all possible positions. -/
def insertedDelta {N : ℕ} (s : Side) (c b : ℕ) (j : Class) (σ : Ranks N) : ℝ :=
  Local.average (weaves [N] (word σ)) (fun t =>
    Local.chosenScore N s c b (leftContinuation j) (rightContinuation j) (word σ) t -
    Local.ordinaryScore N s false (leftContinuation j) t)

theorem pair63_shuffle {N : ℕ} {p : Prog} {T : List Obs} {s : Side}
    {A B : Finset Local.Order} {a b c : ℕ}
    (h : Split N p T s A B 31 31 a b) (hc : Top (residual A a) c) (j : Class) :
    1 + (∑ σ ∈ wins N p T a b, insertedDelta s c b j σ) / (wins N p T a b).card =
      correction 1 (massA j) (massB j) :=
  (Local.change_by_insertion (k := 30) h hc (by decide)
    left_realizes (right_realizes j) []).trans (pair63 j)

end OpenProfiles

/-! The right prefix is retained exactly on a successful ordinary
ascent or on a retained guard, conditional on finding a known triple.
The following formulas separate the filters from the seven-key statistic.
They also retain the two different sources of guarded right mass. -/

def retain (guarded : Bool) (d : ℝ) (t : Step) : ℝ :=
  match t.next with
  | U => 0
  | D _ => if guarded then 0 else d
  | E _ => if guarded then d else 0

def keptD (d : ℝ) := eval (transitions 15 (D false) L) (retain false d)
def keptE (i : Bool) (d : ℝ) := eval (transitions 15 (E i) L) (retain true d)

theorem kept_directed (d : ℝ) : keptD d = d/31 := by
  norm_num [keptD,transitions,Guard.ordinary,highProb,retain]
  ring

theorem kept_guarded (i : Bool) (d : ℝ) : keptE i d = (2/31)*d := by
  norm_num [keptE,transitions,retain,q]

def rightWithWin (skip : Bool) (j : ℕ) :=
  (14/30+1/30)*keptD (if skip then 1/2 else 0) +
    (15/(29*30))*keptE true (nextKnown (opened skip j))

def retained (c : ℕ) :=
  (14/29)*((29/30)*keptD belowKnown + (1/30)*keptE false 1) +
    inspect 0 rightWithWin c

theorem retained_eq (c : ℕ) : retained c = right c := by
  have e : rightWithWin = rightU := by
    funext skip j
    rw [rightWithWin,rightU,kept_directed,kept_guarded]
    ring
  rw [retained,right,e,kept_directed,kept_guarded]
  ring

def massFromA (_ : ℕ) := (14/29)*(1/30)*keptE false 1
def massFromB := inspect 0 (fun skip j => (15/(29*30))*keptE true (nextKnown (opened skip j)))

theorem retained_masses :
    combine retained ((keptD p13 + keptD p18)/2) ((keptD p13 + keptD p13)/2) = rightMass ∧
    combine massFromA 0 0 = aMass ∧ combine massFromB 0 0 = bMass := by
  have e₁ : massFromA = aRight := by
    funext c
    rw [massFromA,aRight,kept_guarded,mul_one]
  have e₂ : massFromB = bRight := by
    have e : (fun skip j => (15/(29*30))*keptE true (nextKnown (opened skip j))) =
        (fun skip j => (15/(29*30))*(2/31)*nextKnown (opened skip j)) := by
      funext skip j
      rw [kept_guarded]
      ring
    funext c
    unfold massFromB bRight
    rw [e]
  have e₃ (u v : ℝ) : (keptD u + keptD v)/2 = ordinaryRight u v := by
    rw [kept_directed,kept_directed,ordinaryRight]
    ring
  rw [funext retained_eq,e₁,e₂,e₃,e₃]
  exact ⟨rfl,rfl,rfl⟩

section Assembly
open HeapBounds.Shuffle

/-- A separate local comparison transcript is allowed in each class. -/
structure Instance where
  n : ℕ
  prog : Prog
  trace : List Obs
  side : Side
  xs : Finset Local.Order
  ys : Finset Local.Order
  a : ℕ
  b : ℕ
  c : ℕ
  split : Split n prog trace side xs ys 31 31 a b
  exposed : Top (residual xs a) c

/-- This time include the probability of a left win. On a right win
there is no change to the ordinary comparison count. -/
def expectation (z : Instance) (j : Class) : ℝ :=
  let win := wins z.n z.prog z.trace z.a z.b
  ((win.card : ℝ)/(paths z.n z.prog z.trace).card) *
    (1 + (∑ σ ∈ win, insertedDelta z.side z.c z.b j σ)/win.card)

theorem expectation_eq (z : Instance) (j : Class) :
    2 * expectation z j = change 31 [L] left31 (right31 j) := by
  have h := (Local.guard_choice (k := 30) z.split z.exposed).1
  unfold expectation
  dsimp only
  rw [h,pair63_shuffle z.split z.exposed,pair63]
  ring

/-- Two input blocks per output block. The ordinary part and inventory
weights retain their definitions from the lower inventory calculation.
Only the correction is now priced by explicit local insertions. -/
theorem formation_by_shuffles (z : Class → Instance) :
    2*build + 1 + ordinary +
      ((rightMass-aMass-bMass) * (2*expectation (z .directed) .directed) +
        aMass * (2*expectation (z .guardA) .guardA) +
        bMass * (2*expectation (z .guardB) .guardB)) = Truncation.b63 := by
  rw [expectation_eq,expectation_eq,expectation_eq]
  exact formation63

end Assembly

/-- Codes 13 and 18 are unmarked fifteens, with two undirected sevens.
Here a and b are the probabilities of finding a known triple on their
respective paths. -/
def mixed15 (a b : ℝ) : Price :=
  fun w => cost 7 w U (seven 1 a) (seven 1 b)

theorem mixed_prices (a b : ℝ) :
    let d := (a+b)/2
    mixed15 a b [] = 0 ∧
    mixed15 a b [H] = 1 + high 1 d true + 1 ∧
    mixed15 a b [L] = 1 + (high 1 d true + 1)/15 + (14/15)*low 1 d true := by
  dsimp only
  norm_num [mixed15,cost,transitions,Guard.ordinary,eval_append,eval_scale,highProb,
    Step.emit,seven,high,low]
  ring

theorem ordinary_pair (a b c d : ℝ) :
    vacant 15 U (mixed15 a b) (mixed15 c d) = ordinaryFee ((a+b)/2) ((c+d)/2) := by
  obtain ⟨e,f,g⟩ := mixed_prices a b
  obtain ⟨h,i,j⟩ := mixed_prices c d
  norm_num [vacant,cost,transitions,Guard.ordinary,eval_append,eval_scale,highProb,
    Step.emit,e,f,g,h,i,j,ordinaryFee,directed]
  ring

theorem ordinary_codes :
    vacant 15 U (mixed15 (known 2) (known 3)) (mixed15 (known 3) (known 3)) =
      ordinaryFee p13 p18 ∧
    vacant 15 U (mixed15 (known 2) (known 3)) (mixed15 (known 2) (known 3)) =
      ordinaryFee p13 p13 := by
  rw [ordinary_pair,ordinary_pair,p13,p18,show (known 3 + known 3)/2 = known 3 by ring]
  exact ⟨rfl,rfl⟩

end
end HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.guard31
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.right_prices
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.branchA
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.branchB
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.right_open_cost
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.shuffleA
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.shuffleB
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.pair63_shuffle
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.formation63
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.retained_masses
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.formation_by_shuffles
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.PriceLaw.ordinary_codes
