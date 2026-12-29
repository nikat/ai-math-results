import HeapBounds.Layers
import HeapBounds.Fixed

namespace HeapBounds.Truncation
open Routing
noncomputable section

def baseSeq (p : Visits 5 1 51) (K : ℕ) : ℝ :=
  fixed K + (b63 + iter 5 p.total (K-5) []) / 64

theorem base_steps (p : Visits 5 1 51) : OrdinarySteps (baseSeq p) 50 := by
  intro h hh
  have hd := drift p.per_visit 5 (h-5)
  have ph : (2:ℝ)^(h+2) = 2^(h-5+1)*64 := by
    rw [show (64:ℝ) = 2^6 by norm_num, ← pow_add,
      show (h-5+1)+6 = h+2 by omega]
  have cap : (visitBound 5 : ℝ) + 51 ≤ 252 := by norm_num [visitBound]
  unfold baseSeq
  rw [show h+1-5 = h-5+1 by omega,add_sub_add_comm,← sub_div,
    add_sub_add_left_eq_sub,add_div]
  apply (abs_add_le _ _).trans
  apply add_le_add (fixed_step _ hh)
  rw [abs_div,abs_of_pos (show (0:ℝ)<64 by norm_num), ph, ← div_div]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact hd.trans (div_le_div_of_nonneg_right cap (by positivity))

def baseData (p : Visits 5 1 51) (t : Tally 5 14 massR) : RawBase where
  seq := baseSeq p
  step := base_steps p
  table := t
  price := t.observed p.total
  bound i := by
    have z := p.range (t.rows.get i).1
    have hl : ((t.rows.get i).1.length : ℝ) ≤ 45 := by
      exact_mod_cast (t.length i)
    refine ⟨z.1,z.2.trans ?_⟩
    norm_num [visitBound]
    linarith
  fixed := fixed 50 + b63/64
  cut := by rw [t.exact]; unfold baseSeq; ring

end
end HeapBounds.Truncation
