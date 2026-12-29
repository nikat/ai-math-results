import HeapBounds.NavOrdinary
import HeapBounds.NavPotential
import HeapBounds.UpperDriver

/-! Ordinary comparison, followed by the vacant fill under the
winning maximum. The continuation is arbitrary. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest
namespace Layout
variable {n v h p : ℕ} {a : Level n v h p} {l : Layout a}
variable {e : IsEmpty a.Pending} {d : l.Driver}


def fresh (l : Layout a) (e : IsEmpty a.Pending) (d : l.Driver) (x : ℕ)
    (b g : l.Group) (w : (l.next e).Group → Prog) :=
  (l.next e).vacant (l.climb e d) x b.1 (.dir b.2 g) w

def merge (l : Layout a) (e : IsEmpty a.Pending) (d : l.Driver) (x : ℕ)
    (b g : l.Group) (w : (l.next e).Group → Prog) :=
  greater b.1 g.1 (l.fresh e d x b g w) (l.fresh e d x g b w)

theorem Sound.merge_ok (hd : l.Sound e d) (t : Target) (c : Ctx) (x : ℕ)
    (b g : l.Group) (w : (l.next e).Group → Prog) (f : a.Next → ℝ)
    (ok : (l.next e).onGroup t c w f) :
    t.Paid (c.plug (Forest.insert x (.pair (l.full b) (l.full g))))
      (l.merge e d x b g w)
      ((Nav.combine a e (l.mark b.2) (l.mark g.2)).price f) := by
  have eq : (l.body b.2).size = (l.body g.2).size := by
    have := l.body_size b.2
    have := l.body_size g.2
    omega
  erw [Nav.combine,Step.tests_price,Step.mix_price,Nat.cast_one]
  exact Target.fair (c:=c.snd (single x)) (x:=b.1) (y:=g.1) eq
    (hd.raised.vacancy t c x b.1 (.dir b.2 g) w f ok)
    (hd.raised.vacancy t c x g.1 (.dir g.2 b) w f ok)

theorem Sound.merge_cost (hd : l.Sound e d) (t : Target) (c : Ctx) (x : ℕ)
    (b g : l.Group) (w : (l.next e).Group → Prog) (z : ℝ)
    (k r : ℕ) (hn : 1 < n) (nk : n = 2^(k+1)-1)
    (ok : (l.next e).onGroup t c w
      (fun u => z + iter (k+1) (Nav.price (a.upper e) (noneAbove e) u) r [])) :
    t.Paid (c.plug (Forest.insert x (.pair (l.full b) (l.full g))))
      (l.merge e d x b g w)
      (z + iter (k+1) (Nav.fee n) r [] +
        iter k (Nav.price a e (l.mark b.2)) (r+1) [] +
        iter k (Nav.price a e (l.mark g.2)) (r+1) []) := by
  apply (hd.merge_ok t c x b g w _ ok).change
  let F (u : a.Next) (s : Routing.Word) := (a.joined e).quote u (letters s)
  erw [Nav.iter_step _ (k+1) r F]
  have a1 : (fun s => (Nav.combine a e (l.mark b.2) (l.mark g.2)).price (fun u => F u s)) =
      (fun s => Nav.fee n s + route n (Nav.price a e (l.mark b.2)) s +
        route n (Nav.price a e (l.mark g.2)) s) := funext (Nav.alignment a e hn _ _)
  rw [a1,Nav.iter_add,Nav.iter_add]
  have e₁ (u : a.S) : iter (k+1) (route n (Nav.price a e u)) r [] =
      iter k (Nav.price a e u) (r+1) [] := by
    exact (congrArg (fun m => iter (k+1) (route m (Nav.price a e u)) r []) nk).trans
      (Nav.advance k r _ _)
  rw [e₁,e₁]
  ring

#print axioms Sound.merge_cost
end Layout

end
end HeapBounds.Upper
