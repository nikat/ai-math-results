import MSSC.OrbitRoute

/-! Process the common groups first and the parts second. Pairing each
label with its part keeps all occurrences, including repeated labels. -/
namespace MSSC.RAM.Flow.PanelK
open Covering Covering.Bundle MosaicK OrbitK

theorem permute_batches {G P X : Type} (gs : List G) (ps : List P)
    (xs : P → List X) (pick : G → P → List X)
    (each : ∀ p ∈ ps, (gs.flatMap fun g => pick g p).Perm (xs p)) :
    (gs.flatMap fun g => ps.flatMap fun p => (pick g p).map (Prod.mk p)).Perm
      (ps.flatMap fun p => (xs p).map (Prod.mk p)) := by
  refine (SweepK.flatMap_swap gs ps (fun g p => (pick g p).map (Prod.mk p))).trans ?_
  apply Tier.flatMap_perm
  intro p hp
  have perm := (each p hp).map (Prod.mk p)
  rw [List.map_flatMap] at perm
  exact perm

variable {n : Nat} (F : Fin n → Bool) (J : Index n) (i R m : Nat)
    (gs : List (List (Index n))) (ps : List (Part n)) (xs : Part n → List (Join.Label n))

def batchLabels (g : List (Index n)) (p : Part n) :=
  (xs p).filter fun l =>
    decide (base F (p.stage i).D (shiftFor F (p.stage i).D J l) l ∈ g)

theorem batches_perm
    (same : ∀ p ∈ ps, groups F (p.stage i).D J R m = gs)
    (right : ∀ p ∈ ps, ∀ l ∈ xs p, ∀ j, F j = true → bitsOf J j = bitsOf l.2 j) :
    (gs.flatMap fun g => ps.flatMap fun p =>
      (batchLabels F J i xs g p).map (Prod.mk p)).Perm
        (ps.flatMap fun p => (xs p).map (Prod.mk p)) := by
  apply permute_batches gs ps xs (batchLabels F J i xs)
  intro p hp
  rw [←same p hp]
  exact route_perm F (p.stage i).D J R m (xs p) (right p hp)

end MSSC.RAM.Flow.PanelK
