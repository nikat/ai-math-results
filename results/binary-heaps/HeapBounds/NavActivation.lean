import HeapBounds.NavFlow

/-! The first guard adds exactly its signed difference. In the
empty case the terminal cost is independent of both choices. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 330000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

namespace Wake
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}


variable {V H k : ℕ} {M : Machine a.Next V H}
  (D : Turn l) (accept : a.Pair → Bool) (hv : V ≤ visitBound k)
  (hc : (H:ℝ) ≤ finishBound k)

theorem Flow.trigger (q : Flow a M) (x y : a.S) (w : Guard.Word) (z : Guard.Letter) :
    let f := fun i => M.quote i (z::w)
    (D.select accept x y).price f = f (a.unknown x y) +
      D.reward accept (delta a (fun t => f (.inl t))) x y := by
  let f := fun i => M.quote i (z::w)
  let g := fun i => M.quote i w
  have d (x y) : f (a.dir x y) = oriented a x y g (letter z) :=
    (M.price _ z w).trans (q.direct x y g _)
  have u : f (a.unknown x y) =
      Prob.half.combine (oriented a x y g (letter z)) (oriented a y x g (letter z)) + 1 :=
    (M.price _ z w).trans (q.plain x y g _)
  have hs (i j) : D.stable i (fun t => f (a.dir t j)) := by
    simp only [d]
    exact D.stable_oriented _ _ _ _
  change (D.select accept x y).price f = f (a.unknown x y) + _
  rw [D.select_price accept x y f hs,d,d,u]

def first (a : Level n v h p) (M : Machine a.Next V H) (hv : V ≤ visitBound k)
    (hc : (H:ℝ) ≤ finishBound k) (t : a.Pair) : Pay :=
  (M.first hv hc (a.initial (Dist.point t))).diff

theorem first_delta (w : Routing.Word) (b : Bool) (t : a.Pair) :
    first a M hv hc t (b::w) =
      delta a (fun z => M.quote (.inl z) (letters (b::w))) t := by
  simp only [first,Switch.diff,Switch.test,List.cons_ne_nil,ite_false,Machine.first,
    Machine.fromLaw_total,Level.initial,Level.selected,Dist.map,Dist.bind,Dist.point,delta]

theorem first_zero (h : M.finish = a.finishNext) (t : a.Pair) :
    first a M hv hc t [] = 0 := by
  have e := M.empty hv hc (a.initial (Dist.point t)) (by rw [h]; exact a.same_finish _)
  rw [first,Switch.diff,e]
  simp [Switch.test]

theorem Turn.empty (x y : a.S) :
    D.reward accept (fun _ => 0) x y = 0 := by
  have h (u v) : bonus a accept (fun _ => 0) u v = 0 := by
    cases u <;> cases v <;> simp [bonus]
  simp only [reward,extra,h,Dist.const,Prob.combine,mul_zero,add_zero]

theorem iter_bonus (g : a.Pair → Pay) (k d : ℕ) (w : Routing.Word) (x y : a.S) :
    iter k (fun u => bonus a accept (fun z => g z u) x y) d w =
      bonus a accept (fun z => iter k (g z) d w) x y := by
  cases x <;> cases y <;> simp only [bonus,Nav.iter_const]
  split <;> simp only [Nav.iter_const]

theorem Turn.iter_extra (g : a.Pair → Pay) (k d : ℕ) (w : Routing.Word) (x y : a.S) :
    iter k (fun u => D.extra accept (fun z => g z u) x y) d w =
      D.extra accept (fun z => iter k (g z) d w) x y := by
  unfold extra
  rw [← Inventory.Routed.exchange_iter (D.action x).out k
    (fun z u => bonus a accept (fun t => g t u) z y)]
  simp only [iter_bonus]

theorem Turn.iter_reward (g : a.Pair → Pay) (k d : ℕ) (w : Routing.Word) (x y : a.S) :
    iter k (fun u => D.reward accept (fun z => g z u) x y) d w =
      D.reward accept (fun z => iter k (g z) d w) x y := by
  let p := Dist.mix Prob.half (Dist.point (x,y)) (Dist.point (y,x))
  have h := Inventory.Routed.exchange_iter p k
    (fun z u => D.extra accept (fun t => g t u) z.1 z.2) d w
  simp only [Turn.iter_extra] at h
  exact h.symm

end Wake
end
end HeapBounds.Upper
