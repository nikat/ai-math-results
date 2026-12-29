import HeapBounds.NavGate

/-! Formation prices through any remaining ordinary levels. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

namespace Wake
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}


open Layout (corrected debit noneAbove)
open Turn (margin)
variable (a : Level n v h p) (e : IsEmpty a.Pending) (k d : ℕ)

theorem corrected_sum (hn : 1 < n) (nk : n = 2^(k+1)-1) (hk : 5 ≤ k) (x y : a.S) :
    (Nav.combine a e x y).price (corrected (a.upper e) (noneAbove e) (k+1) d) =
      corrected a e k (d+1) x + corrected a e k (d+1) y := by
  let F (u : a.Next) (s : Routing.Word) := (a.joined e).quote u (letters s)
  have eq : corrected (a.upper e) (noneAbove e) (k+1) d =
      fun t => -debit (k+1) d + iter (k+1) (F t) d [] := by
    funext t
    exact sub_eq_neg_add _ _
  erw [eq,Nav.iter_step _ (k+1) d F]
  have a1 : (fun s => (Nav.combine a e x y).price (fun u => F u s)) =
      (fun s => Nav.fee n s + route n (Nav.price a e x) s +
        route n (Nav.price a e y) s) := funext (Nav.alignment a e hn _ _)
  rw [a1,Nav.iter_add,Nav.iter_add]
  have e₁ (u : a.S) : iter (k+1) (route n (Nav.price a e u)) d [] =
      iter k (Nav.price a e u) (d+1) [] := by
    exact (congrArg (fun m => iter (k+1) (route m (Nav.price a e u)) d []) nk).trans
      (Nav.advance k d _ _)
  rw [e₁,e₁,Layout.split_debit k d hk,← show Nav.fee n = Nav.fee (2^(k+1)-1) by rw [nk]]
  unfold corrected
  ring

theorem form_eq (t : a.Pair) (f : a.Next → ℝ) :
    margin a e f t =
      1 + (a.form (Dist.point t) true).price f - (a.form (Dist.point t) false).price f := by
  simp only [margin,delta,Level.form,Level.selected,Step.price,Step.sample,
    Step.lift,Dist.bind,Dist.point,Dist.add]
  rfl

variable (hv : v+2+1 ≤ visitBound k) (hc : ((h+h+p:ℕ):ℝ) ≤ finishBound k)

def formation (t : a.Pair) : Pay := (a.switchAt e hv hc (Dist.point t) .formation).diff

theorem formation_eq (t : a.Pair) (w : Routing.Word) :
    formation a e k hv hc t w =
      1 + (a.form (Dist.point t) true).price (fun z => (a.joined e).quote z (letters w)) -
        (a.form (Dist.point t) false).price (fun z => (a.joined e).quote z (letters w)) := by
  have h₀ : Switch.test 0 w = 1 := by simp [Switch.test]
  simp only [formation,Level.switchAt,Machine.merge,Switch.diff]
  erw [h₀,Machine.formed_total,Machine.formed_total]

theorem margin_eq (t : a.Pair) :
    margin a e (corrected (a.upper e) (noneAbove e) k d) t =
      iter k (formation a e k hv hc t) d [] := by
  let F (u : a.Next) (s : Routing.Word) := (a.joined e).quote u (letters s)
  have eq : corrected (a.upper e) (noneAbove e) k d =
      fun t => -debit k d + iter k (F t) d [] := by
    funext t
    exact sub_eq_neg_add _ _
  erw [form_eq,eq,funext (formation_eq a e k hv hc t),Inventory.Routed.sub_iter,
    Nav.iter_add,Nav.iter_const,Nav.iter_step,Nav.iter_step]
  unfold F
  ring

end Wake
end
end HeapBounds.Upper
