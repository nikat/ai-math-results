import HeapBounds.Probe

/-!
# Finite scores in the residual pool

The generating variable q charges a factor q^i for score i.
An infinite score contributes zero. We keep masses per *original*
31-key block until forming products. Indices 0 through 4 denote
Ddu, Ddd, Uuu, Uud, Udd. A newly pending seven contributes q
or q^3, and cannot give a finite parent score on its next low visit.
-/
namespace HeapBounds.Inventory.Lower.ThirtyOne
open Fifteen Fifteen.Allocation
noncomputable section

namespace Score

def mark (q : ℝ) (i : ℕ) := if i < 2 then 0 else if i = 2 then 1 else
  if i = 3 then q^2 else q^4

/-- Cases are ordered by the selected triple and the other triple. -/
def byLeaf (i : ℕ) (dd du ud uu : ℝ) : ℝ :=
  if i = 0 then du else if i = 2 then uu else if i = 3 then (du+ud)/2 else dd

def fresh (q : ℝ) := (2 + q^2)/3

def once (q : ℝ) (i : ℕ) :=
  (6/7)*byLeaf i (fresh q*q^2) (fresh q) (q^3) q

def twice (q : ℝ) (i : ℕ) :=
  once q i / 7 + (6/7)*byLeaf i
    ((2*once q 3+once q 4)/3) ((2*once q 2+once q 3)/3) 0 0

def stay (q : ℝ) (i j : ℕ) (u : Bool) :=
  if u then mark q i * mark q j else 0

def pick (u : Bool) (f : ℕ → ℕ → ℝ) (i j : ℕ) :=
  if u then (f i j+f j i)/2 else f i j

def visit (q : ℝ) (i j : ℕ) (u : Bool) :=
  (14/15)*pick u (fun a b => once q a * mark q b) i j

def fromLow (q : ℝ) (i j : ℕ) :=
  (14/15)*(twice q i * mark q j + once q i * once q j)/2

def revisit (q : ℝ) (i j : ℕ) (u : Bool) :=
  pick u (fun a b => (14/15)*(once q a * mark q b)/15 +
    (14/15)*fromLow q a b) i j

/-- A high return at formation excludes the right prefixes. Thus
the only surviving high returns used here have unmarked winners. -/
def remain (q : ℝ) (i j : ℕ) (u : Bool) :=
  (14/15)*pick u (fun a b =>
    (6/7)*byLeaf a 0 0 (q^3) q * mark q b) i j

/-- For a low call on the next level, the child changed at formation
is chosen half the time in the U branch. A D branch exposes it surely. -/
def mergeScore (later : Bool) (v r h b c : ℝ) :=
  if later then (30/31)*(h*b/31 + (30/31)*(r*b + v*c)/2)
  else (30/31)*v*b

def plainPair (q : ℝ) (later : Bool) (i j : ℕ) (u : Bool) (b c : ℝ) :=
  mergeScore later (visit q i j u) (revisit q i j u) (remain q i j u) b c

def guardedA (q : ℝ) (later : Bool) (b : ℝ) :=
  if later then (29/31)*(30/31)*
    ((1/7)*visit q 0 2 true + (2/7)*visit q 3 2 true +
      (4/7)*(1-rightMass/leftMass)*visit q 2 2 true)*b else 0

def onT (q : ℝ) (later : Bool) (i j : ℕ) (u : Bool) :=
  let b := stay q i j u
  let c := visit q i j u
  (14/29)*((29/30)*mergeScore later (afterT (visit q)) (afterT (revisit q))
    (afterT (remain q)) b c + (1/30)*guardedA q later b)

def onU (q : ℝ) (later : Bool) (i j : ℕ) (skip : Bool) :=
  let w := opened skip i
  let o := if skip || i == 2 then 2 else j
  let a := if skip then 3 else 2
  let b := if skip then 3 else if i = 2 then j else 2
  let v := once q w * mark q o
  let upper := (14/15)*(6/7)*byLeaf w (q^2*fresh q) (fresh q) (q^3) q * mark q o
  (14/30)*plainPair q later a b skip v (fromLow q w o) +
    (1/30)*plainPair q later a b skip 0 upper +
    (if later then (15/(29*30))*(29/31)*(30/31)*visit q a b skip*(14/15)*v else 0)

def score (q : ℝ) (later : Bool) (c : ℕ) :=
  let i := c%25/5
  let j := c%5
  onT q later i j (decide (c < 25)) +
    (if c = 18 then onU q later i j true else if c < 25 then
      (onU q later i j false + onU q later j i false)/2 else onU q later i j false)

def pair (q : ℝ) (later : Bool) (i j : ℕ) :=
  (plainPair q later 2 3 true (stay q i j true) (visit q i j true) +
   plainPair q later i j true (stay q 2 3 true) (visit q 2 3 true))/2

def total (q : ℝ) (later : Bool) :=
  combine (score q later) (pair q later 3 3) (pair q later 2 3)

def book (q : ℝ) (later : Bool) :=
  matchCost (score q later) (pair q later 3 3) (pair q later 2 3)

theorem forecast (q : ℝ) (later : Bool) : Forecast (book q later) (total q later) :=
  forecast_match _ _ _
def before (q : ℝ) :=
  (96096*q + 37380*q^2 + 539904*q^3 + 842354*q^4 + 1422114*q^5 + 685776*q^6 +
   3454296*q^7 + 340044*q^8 + 612036*q^9 + 16000*q^10 + 72000*q^11) / 18309375

def after (q : ℝ) :=
  (202888 + 3241296*q + 6427860*q^2 + 15408288*q^3 + 16978880*q^4 +
   50527431*q^5 + 24432462*q^6 + 40868451*q^7 + 38046568*q^8 + 10074612*q^9 +
   4100252*q^10 + 1032000*q^11 + 288000*q^12) / 567590625


set_option maxHeartbeats 36000000 in
set_option maxRecDepth 10000 in
theorem before_exact (q : ℝ) : total q false = before q := by
  norm_num [total,combine,ready_law,score,pair,onT,onU,plainPair,mergeScore,
    guardedA,right_exact,left_exact,afterT,stay,visit,revisit,remain,fromLow,
    pick,twice,once,mark,byLeaf,fresh,opened,before]
  ring

set_option maxHeartbeats 36000000 in
set_option maxRecDepth 10000 in
theorem after_exact (q : ℝ) : total q true = after q := by
  norm_num [total,combine,ready_law,score,pair,onT,onU,plainPair,mergeScore,
    guardedA,right_exact,left_exact,afterT,stay,visit,revisit,remain,fromLow,
    pick,twice,once,mark,byLeaf,fresh,opened,after]
  ring

end Score

end
end HeapBounds.Inventory.Lower.ThirtyOne

#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.before_exact
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.after_exact

