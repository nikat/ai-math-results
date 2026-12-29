import HeapBounds.SerialStart

namespace HeapBounds.Truncation.Concrete.Count.Serial
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Reflect the replacement price by the same integer direct recursion. -/

def init (μ : Dist thirtyOne.Pair) : Law := μ.map (fun t => (.inl t.1,.inl t.2))

variable (μ : Dist thirtyOne.Pair)

def alt (k n : ℕ) := μ.eval fun t => G (tail k n) t.1 t.2

theorem alt_cost (k n : ℕ) :
    alt μ k n = plainCost (thirtyOne.initial μ true) (.L :: tail k n) := by
  change μ.eval (fun t => G (tail k n) t.1 t.2) =
    μ.eval (fun t => (Prob.ratio 30 61 (by decide)).combine
      (E (tail k n) false t.1 t.2) (E (tail k n) true t.2 t.1))
  apply congrArg μ.eval
  funext t
  simp only [G,Prob.combine,Prob.ratio]
  push_cast
  ring

theorem run_cost (k n : ℕ) :
    run k n (init μ) = plainCost (thirtyOne.initial μ false) (.L :: tail k n) := rfl

theorem alt_step (k n : ℕ) :
    alt μ k (n+1) =
      (2*alt μ k n +
       (123+60*(init μ).eval (fun t => inc t.1)+62*(init μ).eval (fun t => inc t.2))/61 +
       31*((init μ).eval (fun t => fee t.1) + run k n (move (init μ))) -
       (run k n (init μ) + (init μ).eval (fun t => inc t.1)) +
       31*((init μ).eval (fun t => fee t.2) + run k n (switch (move (switch (init μ))))))/63 := by
  have e : tail k (n+1) = .L :: tail k n := by rw [tail,List.replicate_succ,List.cons_append]; rfl
  simp only [alt,e,guard_step,div_eq_inv_mul,Dist.add,Dist.mul,Dist.const,Dist.sub]
  rfl

def guarded (g0 : ℕ → ℤ) (baseDen : ℤ) (v : Table) (k : ℕ) : ℕ → ℤ
  | 0 => 61*g0 k*scale 0*den v
  | n+1 =>
    let m := mass v false 0 0
    let a := m .h2 .unit - m .h1 .unit
    let b := m .unit .h2 - m .unit .h1
    2*guarded g0 baseDen v k n + baseDen*scale n*(123*den v+60*a+62*b) + 61*baseDen*(
      31*(scale n*m .fee .unit + direct v k n false 1 0) -
        (direct v k n false 0 0 + scale n*a) +
      31*(scale n*m .unit .fee + direct v k n false 0 1))

theorem guard_general (g0 : ℕ → ℤ) (baseDen : ℤ) {v : Table}
    (h : Aligned v false 0 0 (init μ)) (k : ℕ) (hk : k ≤ 2) (n : ℕ)
    (start_alt : (g0 k : ℝ) = baseDen * alt μ k 0)
    (hn : n ≤ 8) :
    (guarded g0 baseDen v k n : ℝ) = 61*baseDen*scale n*den v*alt μ k n := by
  induction n with
  | zero =>
    rw [guarded]
    push_cast
    rw [start_alt]
    ring
  | succ n ih =>
    rw [guarded]
    dsimp only
    push_cast
    have e : Aligned v false 0 1 (switch (move (switch (init μ)))) := h.swap.next.swap
    have a := h.left (by decide) (by decide)
    have b := h.right (by decide) (by decide)
    rw [ih (by omega),direct_eq k hk _ h.next (by omega) (by omega),
      direct_eq k hk _ h (by omega) (by omega),direct_eq k hk _ e (by omega) (by omega),
      alt_step,a .h2,a .h1,b .h2,b .h1,a .fee,b .fee]
    simp only [value,inc,Dist.sub,scale]
    push_cast
    simp only [pow_succ]
    ring

end
end HeapBounds.Truncation.Concrete.Count.Serial
