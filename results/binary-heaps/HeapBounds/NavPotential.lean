import HeapBounds.RoutedAverage

/-! A routed continuation may include a fixed offset and can be
carried through both a random state and an immediate charge. -/
namespace HeapBounds.Upper.Nav
open Truncation Truncation.Routing Truncation.Concrete Guard.Letter Guard.Mark Finset
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option Elab.async false


theorem iter_const (k d : ℕ) (b : ℝ) (w : Word) : iter k (fun _ => b) d w = b := by
  have constant (m : ℕ) (u : Word) (s : State) : scan m u (fun _ => b) s = b := by
    induction u generalizing s with
    | nil => rfl
    | cons a w ih =>
      cases a <;> simp only [scan,next,ite_true,Bool.false_eq_true,ite_false,ih]
      rw [← two_mul,← mul_assoc,← add_mul,mul_comm (pl m) 2,ph_pl,one_mul]
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    simp only [iter,route,ih,constant]
    ring

theorem iter_add (k : ℕ) (f g : Pay) (d : ℕ) (w : Word) :
    iter k (fun x => f x + g x) d w = iter k f d w + iter k g d w := by
  have e := Inventory.Routed.sub_iter k (fun x => f x + g x) g d w
  simp only [add_sub_cancel_right] at e
  exact sub_eq_iff_eq_add.mp e.symm

theorem iter_step {S : Type} {v : ℕ} (x : Step S v) (k d : ℕ) (f : S → Pay) (b : ℝ)
    (w : Word) : x.price (fun z => b + iter k (f z) d w) =
    b + iter k (fun u => x.price fun z => f z u) d w := by
  simp only [Step.price,Dist.add,Dist.const,Inventory.Routed.exchange_iter x.out k f,
    iter_add k (fun _ => x.fee) (fun u => x.out.eval (fun z => f z u)),iter_const]
  ring

theorem advance (k d : ℕ) (f : Pay) (w : Word) :
    iter (k+1) (route (2^(k+1)-1) f) d w = iter k f (d+1) w := by
  induction d generalizing w with
  | zero => rfl
  | succ d ih =>
    rw [iter,show k+1+d = k+(d+1) by omega,funext ih]
    rfl

end
end HeapBounds.Upper.Nav
