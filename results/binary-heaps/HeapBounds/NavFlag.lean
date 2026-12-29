import HeapBounds.NavActivation

/-! Attach a one-shot policy to a physical parent. A single cover
works for any layer, including the one resolving pending states. -/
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


structure Cover (l : Layout a) (b : Band) where
  pair : l.Group → l.Group → b.l.S
  dir : ℕ → l.Fork → b.l.S
  state : a.Next → b.a.S
  pair_order : ∀ x y, b.l.body (pair x y) = .pair (l.full x) (l.full y)
  dir_order : ∀ x y, b.l.body (dir x y) = .top x (l.forkOrder y)
  pair_mark : ∀ x y, b.l.mark (pair x y) = state (a.unknown (l.mark x.2) (l.mark y.2))
  dir_mark : ∀ x y, b.l.mark (dir x y) = state (.inl (l.forkState y))
  M : Machine a.Next (b.v+1) b.h
  same : ∀ z w, Nav.price b.a b.e (state z) w = M.quote z (letters w)
  flow : Flow a M
  ends : M.finish = a.finishNext

namespace Cover
variable {b : Band} (q : Cover l b) (D : Turn l) (test : a.Pair → Bool)

def flag (x y : l.Group) : Reservation b where
  start := q.pair x y
  actions := (D.select test (l.mark x.2) (l.mark y.2)).map q.state
  play w := D.resolve test x y (fun u => w (q.dir u.1 u.2))
  law := by
    intro t c w f ok
    rw [q.pair_order,Step.map_price]
    apply D.select_ok test t c x y
    intro u
    have h := ok (q.dir u.1 u.2)
    rw [q.dir_order,q.dir_mark] at h
    exact h

variable (hv : b.v+1 ≤ visitBound b.k) (hc : (b.h:ℝ) ≤ finishBound b.k)

def signed (t : a.Pair) := first a q.M hv hc t

theorem word (x y : l.Group) (w : Routing.Word) :
    (q.flag D test x y).cost w =
      Nav.price b.a b.e (b.l.mark (q.pair x y)) w +
      D.reward test (fun t => q.signed hv hc t w) (l.mark x.2) (l.mark y.2) := by
  cases w with
  | nil =>
    have hz : (fun t => q.signed hv hc t []) = (fun _ => 0) :=
      funext (first_zero hv hc q.ends)
    rw [hz,D.empty,add_zero]
    simp only [flag,Reservation.cost,ite_true,Nav.price,Machine.quote,letters,List.map_nil,
      Machine.charge,Machine.close,zero_add]
    rfl
  | cons v w =>
    simp only [flag,Reservation.cost,List.cons_ne_nil,ite_false,Step.map_price,
      q.pair_mark,q.same,signed,first_delta]
    exact q.flow.trigger D test _ _ _ _

theorem routed (x y : l.Group) (d : ℕ) (r : ℕ) :
    iter b.k (q.flag D test x y).cost d [] - Layout.debit b.k d =
      b.shift d (r,q.pair x y) +
      D.reward test (fun t => iter b.k (q.signed hv hc t) d []) (l.mark x.2) (l.mark y.2) := by
  rw [funext (q.word D test hv hc x y),Nav.iter_add,
    D.iter_reward test (q.signed hv hc)]
  unfold Band.shift Layout.corrected
  dsimp only
  ring

def upper (b : Band) : Cover b.l b.rise where
  pair := b.l.unordered b.e
  dir x y := .inl (x,y)
  state := id
  pair_order _ _ := rfl
  dir_order _ _ := rfl
  pair_mark _ _ := rfl
  dir_mark _ _ := rfl
  M := b.a.joined b.e
  same _ _ := rfl
  flow := above_flow b.a b.e
  ends := rfl

open Realization
def five : Cover thirtyOneLabels.l Band.five where
  pair x y := .inr (.inl x,y)
  dir x y := .inl (x,y)
  state := id
  pair_order _ _ := rfl
  dir_order _ _ := rfl
  pair_mark _ _ := rfl
  dir_mark _ _ := rfl
  M := run5
  same _ _ := rfl
  flow := below_flow thirtyOne (by decide)
  ends := rfl

#print axioms five
#print axioms routed
end Cover
end Wake
end
end HeapBounds.Upper
