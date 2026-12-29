import HeapBounds.NavReserve

/-! A designated formation compares roots first. Only its left
winning branch experiments with the additional guard. -/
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


namespace Turn
variable (D : Turn l) (e : IsEmpty a.Pending) (d : l.Driver)

def gateStep (x y : a.S) : Step a.Next (2+(v+2)+1) :=
  let left := (D.follow (fun _ => true) x y).bind (fun z => (a.upper e).vacant true z)
  let right := ((a.upper e).vacant true (.d y x)).lift (w := 2+(v+2)) (by omega)
  (Step.mix Prob.half left right).tests 1

def gate (r : ℕ) (x y : l.Group) (w : (l.next e).Group → Prog) :=
  greater x.1 y.1
    (D.openFirst (fun _ => true) x.2 y
      (fun z => (l.next e).vacant (l.climb e d) r x.1 z w))
    (l.fresh e d r y x w)

theorem gate_ok (hd : l.Sound e d) (t : Target) (c : Ctx) (r : ℕ)
    (x y : l.Group) (w : (l.next e).Group → Prog) (f : a.Next → ℝ)
    (ok : (l.next e).onGroup t c w f) :
    t.Paid (c.plug (Forest.insert r (.pair (l.full x) (l.full y)))) (D.gate e d r x y w)
      ((D.gateStep e (l.mark x.2) (l.mark y.2)).price f) := by
  have he : (l.body x.2).size = (l.body y.2).size :=
    Nat.succ.inj ((l.body_size x.2).trans (l.body_size y.2).symm)
  have fg := D.follow_ok (fun _ => true) t ((c.snd (single r)).above x.1) x.2 y
    (fun z => (l.next e).vacant (l.climb e d) r x.1 z w)
    (fun z => ((a.upper e).vacant true z).price f)
    (fun z => hd.raised.vacancy t c r x.1 z w f ok)
  unfold gateStep
  dsimp only
  erw [Step.tests_price,Step.mix_price,Step.bind_price,Nat.cast_one]
  exact Target.fair (x:=x.1) (y:=y.1) (c:=c.snd (single r)) he fg
    (hd.raised.vacancy t c r y.1 (.dir y.2 x) w f ok)

/-- An ordinary vacant fill transfers the charge for orienting
the winner just as an ordinary visit does. -/
theorem vacancy_stable (x y : a.S) (f : a.Next → ℝ) :
    D.stable x (fun z => ((a.upper e).vacant true (.d z y)).price f) := by
  have q : D.stable x (fun z => (a.high true z).price (fun t => f (a.dir t y))) :=
    D.high x _
  have u : D.stable x (fun z => (a.low true z).price (fun t => f (a.returned y t))) :=
    D.low x _
  have eq (z : a.S) :
      ((a.upper e).vacant true (.d z y)).price f =
        (Prob.reciprocal (2*n+1)).combine
          ((a.high true z).price (fun t => f (a.dir t y)))
          ((a.low true z).price (fun t => f (a.returned y t))) := by
    erw [Level.vacant,Step.mix_price]; rfl
  rw [funext eq]
  exact q.mix u _

def margin (a : Level n v h p) (e : IsEmpty a.Pending) (f : a.Next → ℝ) (t : a.Pair) :=
  delta a (fun z => ((a.upper e).vacant true z).price f) t

theorem gate_eq (x y : a.S) (f : a.Next → ℝ) :
    (D.gateStep e x y).price f = (Nav.combine a e x y).price f +
      D.extra (fun _ => true) (margin a e f) x y / 2 := by
  unfold gateStep Nav.combine
  dsimp only
  erw [Step.tests_price,Step.mix_price,Step.bind_price,Step.lift_price,
    D.follow_price _ x y (fun z => ((a.upper e).vacant true z).price f) (D.vacancy_stable e x y f)]
  conv_rhs => erw [Step.tests_price,Step.mix_price]
  unfold margin
  simp only [Prob.combine,Prob.half,Prob.reciprocal,Nat.cast_ofNat]
  ring!

#print axioms gate_ok
#print axioms gate_eq
end Turn
end Wake
end
end HeapBounds.Upper
