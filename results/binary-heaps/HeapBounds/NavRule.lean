import HeapBounds.NavToken
import HeapBounds.PairingOrder

/-! A rule specifies exactly how the output labels are normalized
before choosing the next batch. Its future value is a function of
labels alone. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


open Inventory Inventory.Pairing

namespace Wake
open Policy
variable {s : Shelf} [Fintype s.live.a.S] [LinearOrder s.live.a.S]

structure Rule (s : Shelf) [Fintype s.live.a.S] where
  p : Policy s
  P : Plan s.live.a.S
  o : OrderLaw s.live.a
  fallback : s.live.a.S
  test : s.live.a.S → Bool

namespace Rule
variable (r : Rule s) (d k : ℕ) (rs : List ℕ)

def pairs (xs : List (Row s (d+1))) :=
  r.P.totalArrange k (Row.label r.o.normal r.fallback) r.test xs

def jobs (xs : List (Row s (d+1))) :=
  (rs.take (2^d)).zip (r.pairs d k xs)

def prepare (ts : List (Row.Token s)) :=
  r.P.totalArrange k (Row.describe (s:=s) r.o.normal r.fallback) r.test ts

theorem prepare_eq (xs : List (Row s (d+1))) :
    r.prepare k (xs.map Row.token) = (r.pairs d k xs).map (Duo.map Row.token) :=
  r.P.total_map k _ r.test xs Row.token _ (Row.token_label _ _)

def price (ts : List (Row.Token s)) (future : List (Row.Token s.next) → ℝ) :=
  let ys := r.prepare k ts
  (ys.map (r.p.tokenRate d)).sum +
    (tokenProduct (s:=s) ((rs.take (2^d)).zip ys)).eval (fun u => future (u.map r.p.nextToken))

theorem price_eq (xs : List (Row s (d+1))) (future : List (Row.Token s.next) → ℝ) :
    r.price d k rs (xs.map Row.token) future =
    ((r.pairs d k xs).map (r.p.rate d)).sum +
      ((r.p.task d).product (r.jobs d k rs xs)).eval
        (fun ms => future (ms.map r.p.nextToken)) := by
  rw [price,r.prepare_eq]
  simp only [List.map_map,Function.comp_def,r.p.token_rate]
  rw [r.p.token_product]
  rfl

theorem realize (xs : List (Row s (d+1))) (future : List (Row.Token s.next) → ℝ)
    (hr : rs.length = 2^(d+1)-1) (hx : xs.length = 2^(d+1))
    (hw : ∀ zs : List (Row s.next d), zs.length = 2^d →
      Solved k (rs.drop (2^d)) zs (future (zs.map Row.token))) :
    Solved k rs xs (r.price d k rs (xs.map Row.token) future) := by
  rw [r.price_eq]
  apply r.p.advance d k rs xs r.P (Row.label r.o.normal r.fallback) r.test
    (fun ms => future (ms.map r.p.nextToken)) hr hx
  intro ys hy
  have a := hw (ys.map (r.p.output d)) (by rwa [List.length_map])
  simp only [List.map_map,Function.comp_def,r.p.token_output] at a ⊢
  exact a

#print axioms realize
end Rule
end Wake
end
end HeapBounds.Upper
