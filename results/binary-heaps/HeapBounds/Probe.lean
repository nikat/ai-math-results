import HeapBounds.Frontier

/-! Two scalar probes of the child chosen on a visit to a 31-key block.
A pending seven retains its Q mark on a high visit, so it contributes
zero to both probes. Nested guards have a separate contribution. -/
namespace HeapBounds.Inventory.Lower.ThirtyOne
open Fifteen Fifteen.Allocation
noncomputable section

namespace Probe

/-- The first test requires a D seven. The stricter test also
requires a marked winning triple. -/
def plain (strict : Bool) (d : ℝ) : ℝ := if strict then d else 1
def at7 (strict : Bool) (i : ℕ) : ℝ := plain strict (known i)

def returned (strict : Bool) (i : ℕ) : ℝ :=
  let both : ℝ := if i = 1 ∨ i = 4 then 1 else 0
  at7 strict i/7 + (6/7)*((known i-both)*plain strict (1/6) +
    both*plain strict (2/3))

def unchanged (s : Bool) (i j : ℕ) (u : Bool) : ℝ := avgDir u i j (at7 s)

def down7 (s : Bool) (i j : ℕ) : ℝ :=
  at7 s i / 15 + (14/15)*((returned s i + at7 s j)/2)

def touch (s : Bool) (i j : ℕ) (u : Bool) : ℝ :=
  if u then (down7 s i j+down7 s j i)/2 else down7 s i j

def join (h l b : ℝ) : ℝ := h/31 + (30/31)*((l+b)/2)

def onT (s : Bool) (i j : ℕ) (u : Bool) : ℝ :=
  (14/29)*((29/30)*join (afterT (unchanged s)) (afterT (touch s)) (unchanged s i j u)
    + (1/30)*(29/31)*afterT (unchanged s))

def onU (s : Bool) (i j : ℕ) (skip : Bool) : ℝ :=
  let w := opened skip i
  let o := if skip || i == 2 then 2 else j
  let a := if skip then 3 else 2
  let b := if skip then 3 else if i = 2 then j else 2
  let h := unchanged s a b skip
  let l := touch s a b skip
  (14/30)*join h l ((returned s w + at7 s o)/2) +
    (1/30)*join h l (plain s (nextKnown w)) + (15/(29*30))*(29/31)*h

def probe (s : Bool) (c : ℕ) :=
  let i := c%25/5
  let j := c%5
  onT s i j (decide (c < 25)) +
    (if c = 18 then onU s i j true else if c < 25 then
      (onU s i j false + onU s j i false)/2 else onU s i j false)

def pair (s : Bool) (i j : ℕ) : ℝ :=
  (join (unchanged s 2 3 true) (touch s 2 3 true) (unchanged s i j true) +
   join (unchanged s i j true) (touch s i j true) (unchanged s 2 3 true))/2

def rate (s : Bool) := combine (probe s) (pair s 3 3) (pair s 2 3)

def raw (s : Bool) := matchCost (probe s) (pair s 3 3) (pair s 2 3)

theorem forecasts (s : Bool) : Forecast (raw s) (rate s) := forecast_match _ _ _

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
theorem broad : rate false = 8021/9765 := by
  norm_num [rate,combine,ready_law,probe,pair,onT,onU,join,unchanged,touch,afterT,
    down7,returned,at7,avgDir,plain,known,opened,nextKnown,doDelay]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 6000 in
theorem strict_rate : rate true = 1109/3255 := by
  norm_num [rate,combine,ready_law,probe,pair,onT,onU,join,unchanged,touch,afterT,
    down7,returned,at7,avgDir,plain,known,opened,nextKnown,doDelay]

/-- The selected left blocks have broad score one and strict score
zero. A right win still uses the ordinary rule. The two nested guard
classes retain a right prefix in two of the 31 low slots. -/
def highPool : Count := fun k s => (1/63)*(raw false k s - rightCount k s)

def reserved : Count := fun k s => (1/31)*(raw true k s + 2*(countA k s + countB k s))

def freePool : Count := fun k s => (62/63)*(1-rightCount k s-reserved k s)

theorem forecastY : Forecast highPool Pricing.y := by
  have h := ((forecasts false).sub forecastRight).scale (1/63)
  rw [broad,right_exact] at h
  norm_num [Pricing.y] at h ⊢
  exact h

theorem forecastT : Forecast freePool Pricing.t := by
  have a := ((forecasts true).add ((forecastA.add forecastB).scale 2)).scale (1/31)
  have h := (((Forecast.const 1).sub forecastRight).sub a).scale (62/63)
  rw [strict_rate,right_exact,right_pieces.1,right_pieces.2.1] at h
  norm_num [Pricing.t] at h ⊢
  exact h

end Probe

end
end HeapBounds.Inventory.Lower.ThirtyOne
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Probe.forecastY
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Probe.forecastT

