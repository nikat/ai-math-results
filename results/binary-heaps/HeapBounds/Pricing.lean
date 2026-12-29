import HeapBounds.Variational

/-! Accounting for the active inventories. The local rank kernels and
truncation estimates are paper arguments, not axioms. -/
namespace HeapBounds
namespace Pricing
noncomputable section

def x : ℝ := 2176245913784 / 141846978515625
def y : ℝ := 379 / 29295
def z : ℝ := 15877277258732 / 1390100389453125
def t : ℝ := 198292 / 205065
def u : ℝ := x - y + z
def v : ℝ := t - x - z
def w6 : ℝ := v * (126/127) * (62/63)
def w7 : ℝ := w6 * (254/255) * (126/127)
def q7 : ℝ := v / 127
def q8 : ℝ := w6 / 255

theorem supply : 0 < y ∧ y < x ∧ 0 < v ∧ 0 < q7 ∧ 0 < q8 ∧
    q7 < u * (126/127) ∧ q8 < (u * (126/127) - q7) * (254/255) := by
  norm_num [q8,q7,w6,v,u,x,y,z,t]

/-- Prices conditional on an eligible formation or a first visit opportunity.
At level six the first visit price already includes the two code filters. -/
structure Prices where
  guard6 : ℝ
  guard7 : ℝ
  guard8 : ℝ
  first6 : ℝ
  first7 : ℝ
  first8 : ℝ

def guards (p : Prices) : ℝ :=
  y/128*p.guard6 + q7/256*p.guard7 + q8/512*p.guard8

def firsts (p : Prices) : ℝ :=
  v*(126/127)/63/2/128*p.first6 +
  w6*(254/255)/127/2/256*p.first7 +
  w7*(510/511)/255/2/512*p.first8

def UpperPrices (p : Prices) : Prop :=
  p.guard6 ≤ -0.17503328 ∧ p.guard7 ≤ -0.25840265 ∧ p.guard8 ≤ -0.38555582 ∧
  p.first6 ≤ -0.12533 ∧ p.first7 ≤ -0.30250000 ∧ p.first8 ≤ -0.52191019

theorem price_bound (p : Prices) (hp : UpperPrices p) :
    guards p ≤ -0.00002787478 ∧ firsts p ≤ -0.00001331235 := by
  obtain ⟨a,b,c,d,e,f⟩ := hp
  constructor
  · unfold guards
    have hy := supply.1
    have ha := supply.2.2.2.1
    have hb := supply.2.2.2.2.1
    apply le_trans (b := y/128*(-0.17503328) + q7/256*(-0.25840265) + q8/512*(-0.38555582))
    · gcongr
    · norm_num [q7,q8,w6,v,t,x,y,z]
  · unfold firsts
    have hv := supply.2.2.1
    have hw : 0 < w6 := by unfold w6; positivity
    have hu : 0 < w7 := by unfold w7; positivity
    apply le_trans (b := v*(126/127)/63/2/128*(-0.12533) +
      w6*(254/255)/127/2/256*(-0.30250000) + w7*(510/511)/255/2/512*(-0.52191019))
    · gcongr
    · norm_num [w7,w6,v,t,x,z]

theorem enclosure {b a g f : ℝ}
    (hb : b ∈ Set.Icc (1.519025218144576:ℝ) 1.519025218173543)
    (ha : a ∈ Set.Icc (-0.000007724553523:ℝ) (-0.000007724553005))
    (hg : g ∈ Set.Icc (-0.000027874789003:ℝ) (-0.000027874787221))
    (hf : f ∈ Set.Icc (-0.000013312889437:ℝ) (-0.000013312888794)) :
    b+a+g+f ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523 := by
  constructor
  · linarith [hb.1,ha.1,hg.1,hf.1]
  · linarith [hb.2,ha.2,hg.2,hf.2]

end
end Pricing
end HeapBounds
