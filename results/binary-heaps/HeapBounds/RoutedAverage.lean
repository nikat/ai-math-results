import HeapBounds.VisitExpansion

/-! Arbitrarily many ordinary ancestors can be routed before taking
the expectation over a population. The geometric drift gives a cap
that does not depend on the height of the input. -/
namespace HeapBounds.Inventory.Routed
open Truncation Truncation.Routing Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option Elab.async false


variable {α : Type}

theorem exchange_scan (d : Concrete.Dist α) (m : ℕ) (w : Word)
    (f : α → Routing.Law) (s : State) :
    d.eval (fun x => scan m w (f x) s) =
    scan m w (fun u => d.eval (fun x => f x u)) s := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    cases a <;> simp only [scan,next,Bool.false_eq_true,ite_false,ite_true,
      Dist.add,Dist.mul,ih]

theorem exchange_iter (d : Concrete.Dist α) (k : ℕ) (f : α → Pay) (h : ℕ) (w : Word) :
    d.eval (fun x => iter k (f x) h w) =
      iter k (fun u => d.eval (fun x => f x u)) h w := by
  induction h generalizing w with
  | zero => rfl
  | succ h ih =>
    simp only [iter,route,div_eq_inv_mul,Dist.mul,Dist.add,
      exchange_scan d _ _ (fun x z => iter k (f x) h z.2),ih]

theorem sub_iter (k : ℕ) (f g : Pay) (h : ℕ) (w : Word) :
    iter k (fun u => f u - g u) h w = iter k f h w - iter k g h w := by
  have sub (m : ℕ) (a : Word) (u v : Routing.Law) (s : State) :
      scan m a (fun t => u t - v t) s = scan m a u s - scan m a v s := by
    induction a generalizing s with
    | nil => rfl
    | cons a w ih =>
      cases a <;> simp only [scan,next,Bool.false_eq_true,ite_false,ite_true,ih]
      ring
  induction h generalizing w with
  | zero => rfl
  | succ h ih =>
    simp only [iter,route,ih,sub _ _ (fun z => iter k f h z.2) (fun z => iter k g h z.2)]
    ring

theorem cap {f : Pay} {B : ℝ} (a : Lipschitz f B) (h : 0 ≤ B) (k n : ℕ) :
    |iter k f n []| ≤ |f []| + B := by
  have b := geometric_step (a:=fun t => iter k f t []) (K:=0)
    (C:=B) (fun t _ => drift a k t)
  have w := finite_drift b (Nat.zero_le n)
  simp only [pow_zero,div_one,iter] at w
  have d : |iter k f n [] - f []| ≤ B := w.trans (sub_le_self _ (by positivity))
  have e := abs_sub_le (iter k f n []) (f []) 0
  simp only [sub_zero] at e
  exact e.trans ((add_le_add d le_rfl).trans_eq (add_comm _ _))

theorem diff_bound {k s : ℕ} (p : Switch k s) (hk : k ≤ 50) (n : ℕ) :
    |iter k p.diff n []| ≤ wordBound k s + 2*((visitBound k:ℝ)+finishBound k+s) :=
  (cap p.per_visit (by positivity) k n).trans (add_le_add (p.bounded hk (by simp)) le_rfl)

end
end HeapBounds.Inventory.Routed
