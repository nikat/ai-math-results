import HeapBounds.StakeSecond

/-! The four test identities follow from a single verified score table
and eight disjoint token intervals. Only the exact real semantics
of the direct (unpartitioned) counter is needed for this comparison. -/
namespace HeapBounds.Truncation.Concrete.Stake
open Boundary
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem total : Charged 0 36 answer := by
  let sum := V.add (V.add (V.add (V.add (V.add (V.add (V.add
    subtotal0 subtotal1) subtotal2) subtotal3) subtotal4) subtotal5) subtotal6) subtotal7
  have e : sum.same answer = true := by unfold sum; decide +kernel
  have s₁ := join (by decide : 0 ≤ 2) (by decide) (charge piece0) (charge piece1)
  have s₂ := join (by decide) (by decide) s₁ (charge piece2)
  have s₃ := join (by decide) (by decide) s₂ (charge piece3)
  have s₄ := join (by decide) (by decide) s₃ (charge piece4)
  have s₅ := join (by decide) (by decide) s₄ (charge piece5)
  have s₆ := join (by decide) (by decide) s₅ (charge piece6)
  rw [← V.eq e]
  exact join (by decide) (by decide) s₆ (charge piece7)

theorem total_ok {v : V} (h : Charged 0 36 v)
    (b i : Bool) : 62 * V.val (.rate b i) v =
        (63 * seed * 32 * 2 * D) * law63.eval (Count.event b i.toNat) := by
  have a := complete h b i
  rw [a,Count.reduce]
  unfold toll
  rw [Dist.mul,Dist.mul,Dist.add,Count.right_law,Count.residual_law]
  ring

theorem exact_test {v : V} (h : Charged 0 36 v)
    {b i : Bool} {a d : ℕ} (hd : 0 < d)
    (hv : 62 * v.read (.rate b i) * d = (63 * seed * 32 * 2 * D) * a) :
    Count.check (Count.folded b i.toNat) a d = true := by
  let x := Count.folded b i.toNat
  have e := total_ok h b i
  rw [← Count.folded_val] at e
  have p : 0 < (63 * seed * 32 * 2 * D:ℝ) := by norm_num [D,seed]
  have f : x.val = (a:ℝ)/d := by
    apply mul_left_cancel₀ p.ne'
    rw [← e,mul_div_assoc',eq_div_iff (show (d:ℝ) ≠ 0 by exact_mod_cast hd.ne')]
    unfold V.val
    exact_mod_cast hv
  change (x.num:ℝ)/x.den = (a:ℝ)/d at f
  rw [div_eq_div_iff (by exact_mod_cast x.pos.ne') (by exact_mod_cast hd.ne'),
    mul_comm (a:ℝ)] at f
  exact decide_eq_true (show x.num*d = x.den*a by exact_mod_cast f)

theorem verified : Count.tests = true := by
  simp only [Count.tests,Bool.and_eq_true]
  exact ⟨⟨⟨exact_test total (b:=false) (i:=false) (by decide) (by decide +kernel),
    exact_test total (b:=false) (i:=true) (by decide) (by decide +kernel)⟩,
    exact_test total (b:=true) (i:=false) (by decide) (by decide +kernel)⟩,
    exact_test total (b:=true) (i:=true) (by decide) (by decide +kernel)⟩

theorem classes : VisitClasses := Count.from_tests verified

#print axioms HeapBounds.Truncation.Concrete.Stake.classes

end
end HeapBounds.Truncation.Concrete.Stake
