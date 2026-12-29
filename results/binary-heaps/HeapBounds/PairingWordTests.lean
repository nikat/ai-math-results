import HeapBounds.PairingRows

/-! Fixed-word forecasts of the six schedules. The first-visit
test may reject a direction after the orientation is exposed. -/
namespace HeapBounds.Inventory.Pairing
open Lower.Sorting Truncation Truncation.Concrete Swap
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false

variable {n v c p : ℕ} {a : Level n v c p}
open Upper Upper.Wake Exposure Lower Finset
namespace Value
variable {l : Upper.Layout a} (D : Turn l) (o : OrderLaw a)
  [Fintype a.S] [LinearOrder a.S] (P : Plan a.S) (q : a.S → Bool)
  (b : a.Pair → Bool)

open Routed (Observed)
open Filter
variable [Fintype a.Known] [DecidableEq a.Known]
variable {o P D q b} {X Y L W : Concrete.Dist a.S} {m u w : ℝ} {U V : Concrete.Dist a.Known}
    (h : Stage o P X Y L W m u w) (hd : Compatible D o)
    {k : ℕ} (hn : 1 < n) (hv : v+2+1 ≤ visitBound k)
    (hc : ((c+c+p:ℕ):ℝ) ≤ finishBound k)
include h hd hn

theorem gate_words (hu : Opens D X U) (hy : Known (a:=a) Y V)
    {r : ℝ} (hr : m/64 = r) :
    Observed (Linear.tests (gate D P)) (U.prod V) r
      (Routed.test a o.empty hv hc .formation) := by
  subst r
  apply Linear.words (gate_linear D P)
  exact fun z => formation h hd hu hy (word o hn hv hc .formation z)

variable (hu : Opens D W U) (hy : Known (a:=a) ((a.machine o.empty).following W .H) V)
    (vac : Vacant (a:=a) W) (qi : o.Invariant q) (high : (a.machine o.empty).Highest W n q)
    {r : ℝ} (hr : w/2 * Transition.loose (n:=n) / n / 64 = r)
include hu hy vac qi high hr

theorem flag_words :
    Observed (Linear.tests (flag D o P q (fun _ => true))) (U.prod V) r
      (Routed.test a o.empty hv hc .firstVisit) := by
  subst r
  apply Linear.words (flag_linear D o P q _)
  intro z
  have t := reservation h hd hu hy vac qi high (unrestricted o) (word o hn hv hc .firstVisit z)
  simpa only [Dist.indicator,ite_true,one_mul] using t

theorem accept_words (hb : FilterTest o b) {t : ℝ} (eb : (U.prod V).probability b = t)
    (ht : 0 < t) :
    Observed (Linear.tests (flag D o P q b)) ((U.prod V).given b) (r*t)
      (Routed.test a o.empty hv hc .firstVisit) := by
  subst t
  subst r
  apply Linear.words (flag_linear D o P q _)
  intro z
  rw [mul_assoc,mul_comm ((U.prod V).probability b),Dist.given_eval _ _ ht]
  exact reservation h hd hu hy vac qi high hb (word o hn hv hc .firstVisit z)

end Value
end
end HeapBounds.Inventory.Pairing
