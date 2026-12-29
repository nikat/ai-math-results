import HeapBounds.NavRule

/-! Compose the three adaptive layers. The fourth step runs the
remaining arbitrary-height ordinary construction with all parcels. -/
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
variable {s : Shelf}
  [Fintype s.live.a.S] [LinearOrder s.live.a.S]
  [Fintype s.next.live.a.S] [LinearOrder s.next.live.a.S]
  [Fintype s.next.next.live.a.S] [LinearOrder s.next.next.live.a.S]
  (r : Rule s) (t : Rule s.next) (u : Rule s.next.next)
  (d k : ℕ) (rs : List ℕ)

def triple (xs : List (Row.Token s)) :=
  r.price (d+2) k rs xs fun ys =>
    t.price (d+1) k (rs.drop (2^(d+2))) ys fun zs =>
      u.price d k ((rs.drop (2^(d+2))).drop (2^(d+1))) zs (fun _ => 0)

theorem tail_length {rs : List ℕ} {d : ℕ} (hr : rs.length = 2^(d+1)-1) :
    (rs.drop (2^d)).length = 2^d-1 := by
  rw [List.length_drop,hr,pow_succ]
  omega

theorem triple_realized (xs : List (Row s (d+3)))
    (hk : k = s.live.k+d+4) (hr : rs.length = 2^(d+3)-1) (hx : xs.length = 2^(d+3)) :
    Solved k rs xs (triple r t u d k rs (xs.map Row.token)) := by
  apply r.realize (d+2) k rs xs _ hr hx
  intro ys hy
  apply t.realize (d+1) k _ ys _ (tail_length hr) hy
  intro zs hz
  apply u.realize d k _ zs _ (tail_length (tail_length hr)) hz
  intro ws hw
  exact Solved.endgame k _ ws (by change k = s.live.k+1+1+1+d+1; omega)
    (tail_length (tail_length (tail_length hr))) hw

#print axioms triple_realized
end Wake
end
end HeapBounds.Upper
