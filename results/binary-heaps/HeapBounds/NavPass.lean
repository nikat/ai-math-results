import HeapBounds.NavPaths
import HeapBounds.NavGatePrice
import HeapBounds.SortingBatch

/-! Active ordinary pairs may be sampled first, leaving postponed
and designated pairs for the separate list of parcels. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


structure Job (b : Band) where
  root : ℕ
  x : b.l.Group
  y : b.l.Group

namespace Job
variable {b : Band} (i : Job b)

def move := Nav.combine b.a b.e (b.l.mark i.x.2) (b.l.mark i.y.2)

def before := Forest.insert i.root (.pair (b.l.full i.x) (b.l.full i.y))

def cost (d : ℕ) := b.shift (d+1) i.x + b.shift (d+1) i.y

theorem accounted (d : ℕ) :
    i.move.price (Layout.corrected b.rise.a b.rise.e (b.k+1) d) = i.cost d :=
  Wake.corrected_sum b.a b.e b.k d b.hn b.nk b.hk _ _

theorem assessed (d : ℕ) (g : b.a.Next → ℝ) :
    i.move.price (fun t => Layout.corrected b.rise.a b.rise.e (b.k+1) d t + g t) =
      i.cost d + i.move.out.eval g := by
  rw [← i.accounted d]
  simp only [Step.price]
  erw [Dist.add _ (Layout.corrected b.rise.a b.rise.e (b.k+1) d) g]
  exact (add_assoc i.move.fee _ _).symm

end Job

def pass (b : Band) (P : ∀ r α, b.l.Paths r α b.d) :
    Task (Job b) b.a.Next b.rise.l.Group where
  before i := i.before
  after := b.rise.l.full
  mark g := b.rise.l.mark g.2
  code i := b.l.merge b.e b.d i.root i.x i.y
  law i := i.move.out
  fee i := i.move.fee
  path i r := (P r _).merge r b.e i.root i.x i.y
  ok i t c w f h := b.sound.merge_ok t c i.root i.x i.y w f h

def pass5 := pass Shelf.base.live paths5
def pass6 := pass Shelf.at6.live paths6
def pass7 := pass Shelf.at7.live paths7
def pass8 := pass Shelf.at8.live paths8

#print axioms pass8
end
end HeapBounds.Upper
