import MSSC.PackDispatchOne
import MSSC.PackDispatchCostAddress

/-! Read a matrix into one private register before an increment.
The same register can be used by every iteration of the order loop.
All setup and loop increments fit a constant multiple of duration. -/
namespace MSSC.Edition2

theorem Scan.increment {I : Type} {S : Scope I} {v : I → Int}
    {T U dest L : I → Nat} {f : I → Nat → Int} (scan : Scan S v T)
    (step : Increment (S.bind v) dest L U f) (room : ∀ i, S.h i ≤ dest i) :
    Increment S dest L (fun i => T i+U i) f := by
  refine ⟨step.width,?_⟩
  intro J D q ctx H area
  let word := fun i => v (q i)
  have next : Dense.Contraction.Array (D.bind word) (fun i => dest (q i))
      (fun i => L (q i)) H :=
    ⟨area.start.bind word,area.output.bind word,area.len.bind word,
      area.room,area.reg,area.init,area.bound⟩
  obtain ⟨out,cmd,eff⟩ := step.run (ctx.bind v) next
  have high (i : J) : D.h i ≤ H i := by
    rw [ctx.same]
    exact (room _).trans ((Nat.le_add_right ..).trans (area.room i))
  have get := (scan.grow ctx.toExtends).grow (Extends.self high)
  exact ⟨out,get.continueWith cmd,eff⟩

namespace Profile.Fixed.Single
noncomputable section

variable {D : Design} {c digit k : ℕ} {F : Fixed D c digit} {s : Sample D}

private theorem fee_flat (n t : ℕ) : fee n (fun _ => t) = n*(t+1) := by
  unfold fee
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul,Nat.add_comm]
    exact congrArg (· + (t+1)) ih

private theorem sum_bound {n p t a q : ℕ}
    (cap : n*p ≤ 5*t) (setup : a ≤ t) (positive : 0 < p) (pow : 0 < q) :
    a + fee n (fun _ => (p+1)*q) ≤ 16*(t*q+1) := by
  have step : (p+1)*q+1 ≤ 3*p*q := by
    rw [Nat.add_mul,Nat.one_mul, Nat.mul_assoc 3]
    have := Nat.le_mul_of_pos_left q positive
    omega
  have le := Nat.mul_le_mul_left n step
  rw [← Nat.mul_assoc,← Nat.mul_assoc, Nat.mul_comm n 3,Nat.mul_assoc 3] at le
  have bound := Nat.mul_le_mul_right q (Nat.mul_le_mul_left 3 cap)
  have total := le.trans bound
  rw [Nat.mul_assoc 3,Nat.mul_assoc 5] at total
  rw [fee_flat]
  have := setup.trans (Nat.le_mul_of_pos_right _ pow)
  omega

theorem menu_time (hc : 2 ≤ c) (hk : 0 < k) (same : s.N = F.base.N)
    (large : s.height k ^ 2 ≤ s.n) :
    price D s.N s.i s.l s.j + fee (s.menu large).count
      (fun _ => (s.passCost digit + 1)*2^(2*Rounds.h s.n)) ≤
      16*(F.duration k s.n+1) :=
  sum_bound (F.pass_time hc hk same large) (F.address_time k s)
    ((Nat.two_pow_pos _).trans_le (s.pass_floor digit)) (Nat.two_pow_pos _)

end
end Profile.Fixed.Single
end MSSC.Edition2
