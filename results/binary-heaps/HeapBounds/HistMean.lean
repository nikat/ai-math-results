import HeapBounds.HistInput

namespace HeapBounds.Truncation.Concrete.Count.Serial.Hist
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem mean (g : Group) (f : S31 → ℝ) :
    (Stake.seed:ℝ)*law31.eval (fun x => Adaptive.funds (family g) x * price (mode g) f x) =
      size g * value g f := by
  have a (p : thirtyOne.S → Bool) (x : thirtyOne.S) :
      ((if p x then 32 else 0:ℕ):ℝ) = 32 * Dist.indicator p x := by
    cases h : p x <;> norm_num [h,Dist.indicator]
  cases g
  · simp only [family,mode,price,id_eq,Adaptive.funds,a left31,mul_assoc,Dist.mul]
    erw [Adaptive.left_law f]
    norm_num [size,family,Adaptive.scale,Stake.seed,value]
    unfold lift
    ring
  · simp only [family,mode,price,id_eq,Adaptive.funds,a right31,mul_assoc,Dist.mul]
    erw [right_law f]
    norm_num [size,family,Adaptive.scale,Stake.seed,value]
    unfold lift
    ring
  · simp only [family,mode,price,id_eq,Adaptive.funds,Stake.units_ok,mul_assoc,Dist.mul,residual_law]
    norm_num [size,family,Adaptive.scale,Stake.seed,value]
    ring
  · exact Adaptive.mean .picked (lift f)
  · exact Adaptive.mean .opened (lift f)
  · exact Adaptive.mean .winner (lift f)
  · exact Adaptive.mean .loser (lift f)

theorem build_ok (g : Group) (f : S31 → ℝ) {s : Rows} (h : build g = some s) :
    (size g : ℝ) * value g f = eval f s := by
  rw [← mean]
  exact (Stake.all31.ok _ _ (add_ok f) (play_ok g f) h).symm

end
end HeapBounds.Truncation.Concrete.Count.Serial.Hist
