import HeapBounds.PairingRaw

/-! Physical formation and reservation bills, with the factor 32
removed and the left-win probability accounted for exactly once. -/
namespace HeapBounds.Upper.Wake.Policy
open Inventory Inventory.Lower Inventory.Lower.Sorting Inventory.Pairing
open Truncation Truncation.Concrete Transition Exposure
open scoped Classical
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 12000
set_option Elab.async false
set_option pp.maxSteps 4000

variable {s : Shelf} (p : Policy s) (d : ℕ) (o : OrderLaw s.live.a)

structure Consistent : Prop where
  turn : Compatible p.D o
  split : o.Invariant p.q
  filter : FilterTest o p.test

theorem routed_pair (phase : Guard.Phase) : PairTest o (routed s p.hv p.hc d phase) := by
  intro i j x y a b
  have e := funext fun w => word o s.live.hn p.hv p.hc phase w a b
  exact congrArg (fun f => Routing.iter (s.live.k+1) f d []) e

theorem gate_stable (c : p.Consistent o) : Stable o (p.gate d) := by
  intro x y
  unfold gate
  rw [stable_extra c.turn (unrestricted o) (p.routed_pair d o .formation) (o.norm x) (o.norm y)]

theorem hold_stable (c : p.Consistent o) : Stable o (p.hold d) :=
  o.split_eq c.split (stable_reward c.turn c.filter (p.routed_pair d o .firstVisit)) false


variable [Fintype s.live.a.S] [LinearOrder s.live.a.S]
    {P : Plan s.live.a.S} {k : ℕ} {σ : Sample k} {test : s.live.a.S → Bool}
    {xs : List (Row s (d+1))} {u : s.live.a.S}
    (h : P.Ready k σ (Row.label o.normal u) test xs) (he : Even xs.length)

local instance (priority := high) : DecidableEq s.live.a.S := LinearOrder.toDecidableEq

def delta (P : Plan s.live.a.S) : Count := fun k σ =>
  Value.gate p.D P (routed s p.hv p.hc d .formation) k σ +
  Value.flag p.D o P p.q p.test (routed s p.hv p.hc d .firstVisit) k σ

theorem no_charge {α : Type} [Fintype α] [DecidableEq α] (b : Bool) (A B : Batch α) :
    charge b A B (fun _ _ => 0) k σ = 0 := by simp [charge]

theorem gate_charge :
    charge false P.first P.second (p.gate d) k σ =
    charge false P.first P.second
      (p.D.extra (fun _ => true) (routed s p.hv p.hc d .formation)) k σ / 2 := by
  simp only [charge,gate,div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

include h he in
theorem rate_sum (c : p.Consistent o) :
    ((P.arrange k (Row.label o.normal u) test xs).map (p.rate d)).sum / (2:ℝ)^k =
      p.delta d o P k σ := by
  have q := invoice d o h he (p.gate_stable d o c)
    (show Stable o (fun _ _ => 0) from fun _ _ => rfl) (p.hold_stable d o c)
  dsimp only [Plan.predicted] at q
  rw [no_charge,gate_charge (P:=P)] at q
  unfold rate delta Value.gate Value.flag Stage.join
  unfold hold surcharge at q
  rw [mul_div_assoc] at q
  exact (show ∀ a b c : ℝ, 32 * a = b/2 + 1/2 * 0 + 1/2 * c →
      a = 1/64 * b + 1/32 * (1/2 * c) from by intros; linarith) _ _ _ q

end
end HeapBounds.Upper.Wake.Policy

#print axioms HeapBounds.Upper.Wake.Policy.rate_sum
