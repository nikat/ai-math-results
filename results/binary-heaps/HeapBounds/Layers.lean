import HeapBounds.Lengths
import HeapBounds.Visit

namespace HeapBounds.Truncation
open Routing
noncomputable section

/-- Conditional changes, before identifying the limit and before clipping
any visit probabilities. -/
def changeSeq {k s : ℕ} (p : Switch k s) (scale : ℝ) (h : ℕ) : ℝ :=
  scale * iter k p.diff (h-k) []

theorem change_steps {k s : ℕ} {scale : ℝ} (p : Switch k s)
    (hk : k ≤ 50) (hs : 0 ≤ scale) :
    GeometricSteps (changeSeq p scale) 50 (hitCharge k s scale) := by
  intro h hh
  have z := drift p.per_visit k (h-k)
  unfold changeSeq hitCharge
  rw [show h+1-k = h-k+1 by omega, ← mul_sub, abs_mul, abs_of_nonneg hs]
  apply (mul_le_mul_of_nonneg_left z hs).trans
  have pw : (2:ℝ)^(h+1) = 2^k * 2^(h-k+1) := by
    rw [← pow_add, show k+(h-k+1) = h+1 by omega]
  rw [pw]
  apply le_of_eq
  field_simp

def changeData {k s : ℕ} {scale d cap : ℝ} (hk : k ≤ 50) (positive : 0 ≤ scale)
    (p : Switch k s) (t : Tally k 13 d) (o : Omitted cap) :
    RawChange k s scale d cap where
  seq := changeSeq p scale
  step := change_steps p hk positive
  table := t
  price := t.observed p.diff
  bound i := p.bounded hk (t.length i)
  cut := by rw [t.exact]; rfl
  omitted := o

/-- Exact mean cost upon formation of a 63-key block according to the
lower inventory. This identifier fixes the value used in the calculation. -/
def b63 : ℝ := 10169638651601/116601423750

end
end HeapBounds.Truncation
