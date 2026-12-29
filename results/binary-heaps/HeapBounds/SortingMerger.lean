import HeapBounds.SortingVacancy

/-! Connect physical local joins to the exact tariff used by the
histogram forecast, for every continuation on the resulting mark. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


open HeldSites.Calendar.Series (visitPrice)

def leftWin (x : ℕ) (b : Bool) (u v : l.Group) (w : Next63) : Prog :=
  if b then
    match u.2,v.2 with
    | .inl (p,k), .inl (q,j) => guard x u.1 p k v.1 q j w
    | _,_ => fill x u.1 (.dir u.2 v) w
  else fill x u.1 (.dir u.2 v) w

def merge63 (x : ℕ) (b : Bool) (u v : l.Group) (w : Next63) :=
  greater u.1 v.1 (leftWin x b u v w) (fill x v.1 (.dir v.2 u) w)

def admissible (b : Bool) (u v : l.Group) :=
  b = true → left31 (l.mark u.2) = true ∧ right31 (l.mark v.2) = true

def bill63 (b : Bool) (u v : l.Group) (f : layer5.S → ℝ) :=
  rate joinCharge b (l.mark u.2) (l.mark v.2) +
  rate (visitPrice f) b (l.mark u.2) (l.mark v.2)

theorem plain_bill (a b : thirtyOne.S) (f : layer5.S → ℝ) :
    Prob.half.combine ((Join.applyJoin (.inr (a,b))).price f)
      ((Join.applyJoin (.inr (b,a))).price f) + 1 =
      rate joinCharge false a b + rate (visitPrice f) false a b := by
  simp only [Parents.rate,Prob.half,Prob.reciprocal,Prob.combine,Step.price,joinCharge,visitPrice,
    Bool.false_eq_true,ite_false]
  push_cast
  ring

theorem matched_bill (a b : thirtyOne.Known) (f : layer5.S → ℝ) :
    Prob.half.combine (((thirtyOne.form (Dist.point (a,b)) true).tests 1).price f)
      ((Join.applyJoin (.inr (.inl b,.inl a))).price f) + 1 =
      rate joinCharge true (.inl a) (.inl b) + rate (visitPrice f) true (.inl a) (.inl b) := by
  change Prob.half.combine _ (((unsealed.vacant true (.d (.inl b) (.inl a))).lift
    (show 10 ≤ 12 by decide)).price f) + 1 =
    1 + (Join.matched (a,b)).fee + (Join.matched (a,b)).out.eval f
  let m : Step layer5.S 12 := (thirtyOne.form (Dist.point (a,b)) true).tests 1
  let n : Step layer5.S 12 := (unsealed.vacant true (.d (.inl b) (.inl a))).lift (by decide)
  have e := Step.mix_price Prob.half m n f
  exact (congrArg (· + 1) e.symm).trans ((add_comm _ (1:ℝ)).trans
    (add_assoc (1:ℝ) (Join.matched (a,b)).fee ((Join.matched (a,b)).out.eval f)).symm)

variable (t : Target) (c : Ctx) (x : ℕ) (w : Next63) (f : layer5.S → ℝ)
variable (ok : labels5.onGroup t c w f)
include ok

theorem merge63_ok (b : Bool) (u v : l.Group) (h : admissible b u v) :
    t.Paid (c.plug (insert x (pair (l.full u) (l.full v))))
      (merge63 x b u v w) (bill63 b u v f) := by
  have eq : (l.body u.2).size = (l.body v.2).size :=
    Nat.add_right_cancel ((l.body_size u.2).trans (l.body_size v.2).symm)
  have r := branch63 t c x v.1 w f ok v.2 u
  cases b with
  | false =>
    have z := branch63 t c x u.1 w f ok u.2 v
    exact (Target.fair (c:=c.snd (single x)) eq z r).change (plain_bill _ _ _)
  | true =>
    obtain ⟨a,d⟩ := h rfl
    rcases u with ⟨i,⟨p,k⟩ | m⟩
    · rcases v with ⟨j,⟨q,n⟩ | s⟩
      · have z := guard_ok t c x i w f ok p k j q n
        exact (Target.fair (c:=c.snd (single x)) eq z r).change (matched_bill _ _ _)
      · exact False.elim (Bool.false_ne_true d)
    · exact False.elim (Bool.false_ne_true a)


end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.merge63_ok
