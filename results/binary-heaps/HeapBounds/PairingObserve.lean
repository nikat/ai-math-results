import HeapBounds.PairingCollect

/-! The three outgoing counts are distinguished by the role
before quotienting. Each outgoing test is then invariant under
the normalization used for the incoming rows. -/
namespace HeapBounds.Upper.Wake.Policy
open Inventory Inventory.Lower Inventory.Lower.Sorting Inventory.Pairing
open Truncation Truncation.Concrete Transition Exposure
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option Elab.async false
set_option pp.maxSteps 4000

variable {s : Shelf} (p : Policy s) (d : ℕ) (o : OrderLaw s.live.a)

def watch [Fintype s.live.a.S] (f : s.live.a.Next → ℝ) (j : Role) := observe s.live.a p.q (o.output f) j

variable [Fintype s.live.a.S] [LinearOrder s.live.a.S]
    {P : Plan s.live.a.S} {k : ℕ} {σ : Sample k} {test : s.live.a.S → Bool}
    {xs : List (Row s (d+1))} {u : s.live.a.S}
    (h : P.Ready k σ (Row.label o.normal u) test xs) (he : Even xs.length)

local instance (priority := high) : DecidableEq s.live.a.S := LinearOrder.toDecidableEq


variable {rs : List ℕ}
    (len : rs.length = (P.totalArrange k (Row.label o.normal u) test xs).length)

include h he len

theorem left_count (f : s.live.a.Next → ℝ) :
    let ys := P.totalArrange k (Row.label o.normal u) test xs
    32 * p.collect d (rs.zip ys) (read (p.watch o f .left)) / (2:ℝ)^k =
      Stage.join (o:=o) P.active (Transition.left s.live.a (o.output f)) k σ := by
  have e : p.watch o f .left .left = Transition.left s.live.a (o.output f) :=
    funext fun _ => left_obs _ _ _ _
  have g : p.watch o f .left .keep = fun _ => 0 :=
    funext fun a => (unneeded s.live.a p.q (o.output f) a).2.2
  have a := forecast p d o h he len (p.watch o f .left)
    (by rw [e]; exact o.left (f:=f))
    (by rw [g]; exact stable_nil o)
  dsimp only at a
  rw [g,e,zero_join,add_zero] at a
  exact a


theorem right_count (f : s.live.a.Next → ℝ) :
    let ys := P.totalArrange k (Row.label o.normal u) test xs
    32 * p.collect d (rs.zip ys) (read (p.watch o f .right)) / (2:ℝ)^k =
      Stage.join (o:=o) P.keep (Transition.right s.live.a (o.output f)) k σ := by
  have e : p.watch o f .right .keep = Transition.right s.live.a (o.output f) :=
    funext fun _ => right_obs _ _ _ _
  have g : p.watch o f .right .left = fun _ => 0 :=
    funext fun a => (unneeded s.live.a p.q (o.output f) a).1
  have a := forecast p d o h he len (p.watch o f .right)
    (by rw [g]; exact stable_nil o)
    (by rw [e]; exact o.right (f:=f))
  dsimp only at a
  rw [g,e,zero_join,zero_add] at a
  exact a


theorem keep_count (c : p.Consistent o) (f : s.live.a.Next → ℝ) :
    let ys := P.totalArrange k (Row.label o.normal u) test xs
    32 * p.collect d (rs.zip ys) (read (p.watch o f .keep)) / (2:ℝ)^k =
      Stage.join (o:=o) P.keep (Transition.split s.live.a p.q true (fun x y => o.output f (s.live.a.unknown x y))) k σ := by
  have e : p.watch o f .keep .keep = Transition.split s.live.a p.q true (fun x y => o.output f (s.live.a.unknown x y)) :=
    funext fun _ => keep_obs _ _ _ _
  have g : p.watch o f .keep .left = fun _ => 0 :=
    funext fun a => (unneeded s.live.a p.q (o.output f) a).2.1
  have a := forecast p d o h he len (p.watch o f .keep)
    (by rw [g]; exact stable_nil o)
    (by rw [e]; exact o.split_eq c.split (o.propagated f) true)
  dsimp only at a
  rw [g,e,zero_join,zero_add] at a
  exact a

end
end HeapBounds.Upper.Wake.Policy

#print axioms HeapBounds.Upper.Wake.Policy.keep_count
