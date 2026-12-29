import HeapBounds.Prices31

/-! # Marginal cost of a 31-key block at the next ordinary join

For a child with high and low costs h and l, the price after the
comparison of child roots is (h+62*l)/63. We only need the mean
of this linear functional. The two children of an undirected node
need not be independent. -/
namespace HeapBounds.Inventory.Lower.ThirtyOne
open Fifteen Fifteen.Allocation
noncomputable section

def price (h l : ℝ) : ℝ := (h + 62*l)/63

def phi (h l : ℝ) : ℝ := (1 + (7/3)*(h+1) + (56/3)*l)/21

theorem phi_eq (h l v : ℝ) :
    let h15 := v+h+1
    let l15 := v+(h+1)/15+(14/15)*l
    price (h15+1) ((h15+1)/31+(30/31)*l15) = v + phi h l := by
  dsimp only [price,phi]
  ring

def regular (u d : ℝ) := phi (high u d true) (low u d true)
def value7 (i : ℕ) := regular (expose i) (known i)
def high7 (i : ℕ) := regular 0 (known i)

/-- A pending seven has a marked triple on the pending side. A high visit
charges 3. A low visit charges 1 for its fill and 1 + 1/6 at the parent. -/
def pending := phi 3 (1+1+1/6)

/-- On an internal low return, known leaves give a retained mark with
probability 1/3. Averaging with the untouched triple yields known
probability 1/6 or 2/3. Otherwise delay creates the pending case. -/
def low7 (i : ℕ) : ℝ :=
  let both : ℝ := if i = 1 ∨ i = 4 then 1 else 0
  high7 i / 7 + (6/7)*((1-known i)*pending +
    (known i-both)*regular 1 (1/6) + both*regular 1 (2/3))

def avgDir (u : Bool) (i j : ℕ) (f : ℕ → ℝ) : ℝ :=
  if u then (f i + f j)/2 else f i

def value15 (i j : ℕ) (u : Bool) : ℝ :=
  (if u then 1 else 0) + avgDir u i j value7

def high15 (i j : ℕ) (u : Bool) : ℝ := avgDir u i j high7

def lowDir (i j : ℕ) : ℝ := high7 i/15 + (14/15)*(1+(low7 i + value7 j)/2)

def low15 (i j : ℕ) (u : Bool) : ℝ :=
  if u then (lowDir i j + lowDir j i)/2 else lowDir i j

def post (h l b : ℝ) : ℝ := h/31+(30/31)*(1+(l+b)/2)

def guardValue (tag : Bool) (d : ℝ) : ℝ :=
  price (high 0 d true + 2 + if tag then 1 else 0) (guarded tag d + 1/31)

def guardPost (tag : Bool) (d b : ℝ) : ℝ :=
  (29/31)*b + (2/31)*guardValue tag d

def afterT (f : ℕ → ℕ → Bool → ℝ) : ℝ :=
  (f 0 2 true + 2*f 3 2 true + 4*f 2 2 true)/7

def firstT (i j : ℕ) (u : Bool) : ℝ :=
  (14/29)*((29/30)*post (afterT high15) (afterT low15) (value15 i j u) +
    (1/30)*guardPost false 1 (afterT value15))

def firstU (i j : ℕ) (skip : Bool) : ℝ :=
  let w := opened skip i
  let o := if skip || i == 2 then 2 else j
  let a := if skip then 3 else 2
  let b := if skip then 3 else if i = 2 then j else 2
  let d := nextKnown w
  let lo := 1+(low7 w + value7 o)/2
  let hi := regular 0 d
  (14/30)*post (high15 a b skip) (low15 a b skip) lo +
    (1/30)*post (high15 a b skip) (low15 a b skip) hi +
    (15/(29*30))*guardPost true d (value15 a b skip)

def heldNext (c : ℕ) : ℝ :=
  let i := c%25/5
  let j := c%5
  firstT i j (decide (c < 25)) +
    (if c = 18 then firstU i j true else if c < 25 then
      (firstU i j false + firstU j i false)/2 else firstU i j false)

def pairNext (i j : ℕ) : ℝ :=
  (post (high15 2 3 true) (low15 2 3 true) (value15 i j true) +
    post (high15 i j true) (low15 i j true) (value15 2 3 true))/2

def ordinary := combine heldNext (pairNext 3 3) (pairNext 2 3)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
theorem ordinary_exact : ordinary = 59972070919/13380491250 := by
  norm_num [ordinary,combine,ready_law,heldNext,pairNext,firstT,firstU,post,afterT,guardPost,
    guardValue,price,guarded,high15,low15,value15,avgDir,lowDir,low7,high7,pending,
    value7,regular,phi,opened,known,nextKnown,expose,doDelay,high,low]


end
end HeapBounds.Inventory.Lower.ThirtyOne
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.ordinary_exact
