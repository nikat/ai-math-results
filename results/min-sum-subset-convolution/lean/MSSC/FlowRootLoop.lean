import MSSC.FlowRootStep
import MSSC.FlowCosts

/-! The square root is computed by a fixed RAM program. The interval
length is at most 2^h with h iterations left. Only the loop invariant
mentions the remaining allowance. -/
namespace MSSC.RAM.Flow.Root
variable {H W q w a b h : Nat} {m t u : Mem}

theorem Same.trans (x : Same m t) (y : Same t u) : Same m u :=
  fun j p r s v z => (y j p r s v z).trans (x j p r s v z)

private theorem loop_eval (reg : Addr H W 19) (bits : 2*w+4 ≤ W)
    (small : q < 2^w) (inv : Inv m q a b)
    (lo : a*a ≤ q) (hi : q < b*b) (upper : b ≤ 2^w) (size : b-a ≤ 2^h) :
    ∃ t k, k ≤ 11*h+1 ∧ Eval H W (.loop 15 3 body) m t k ∧ Same m t ∧ t 11 = q.sqrt := by
  induction h generalizing a b m with
  | zero =>
    rw [Nat.pow_zero] at size
    have gap : b ≤ a+1 := by omega
    exact ⟨m,1,by decide,.done (reg.down (by decide)) (by rw [inv.diff]; omega),
      fun _ _ _ _ _ _ => rfl,by rw [inv.low,finish lo hi gap]⟩
  | succ h ih =>
    by_cases gap : b ≤ a+1
    · exact ⟨m,1,by omega,.done (reg.down (by decide)) (by rw [inv.diff]; omega),
        fun _ _ _ _ _ _ => rfl,by rw [inv.low,finish lo hi gap]⟩
    obtain ⟨la,lb,sa,sb⟩ := mid_split (by omega : a+1 < b) size
    obtain ⟨t,k,hk,step,out,new⟩ := step_eval inv reg bits small upper (by omega)

    have rest : ∃ u l, l ≤ 11*h+1 ∧ Eval H W (.loop 15 3 body) t u l ∧
        Same t u ∧ u 11 = q.sqrt := by
      split at new
      · rename_i high
        exact ih new lo high (by omega) sa
      · rename_i low
        exact ih new (Nat.le_of_not_gt low) hi upper sb
    obtain ⟨u,l,hl,more,out',ans⟩ := rest
    have ret : t 3 ≤ 0 := by
      rw [out 3 (by decide) (by decide) (by decide) (by decide) (by decide),inv.zero]
      decide
    exact ⟨u,1+k+1+l,by omega,.again (reg.down (by decide)) (by rw [inv.diff]; omega)
      step (reg.down (by decide)) ret more,out.trans out',ans⟩

theorem root_eval (z : m 3 = 0) (o : m 5 = 1) (two : m 7 = 2) (arg : m 9 = q)
    (reg : Addr H W 19) (bits : 2*w+4 ≤ W) (small : q < 2^w) :
    ∃ t k, k ≤ 11*w+5 ∧ Eval H W code m t k ∧ Same m t ∧ t 11 = q.sqrt := by
  obtain ⟨t,init',out,inv⟩ := init_eval z o two arg reg bits small
  obtain ⟨hi,upper⟩ := start small
  obtain ⟨u,k,cap,ev,kept,ans⟩ := loop_eval reg bits small inv (Nat.zero_le _) hi upper
    (show q+1-0 ≤ 2^w by omega)
  exact ⟨u,4+k,by omega,init'.seq ev,out.trans kept,ans⟩

end MSSC.RAM.Flow.Root
