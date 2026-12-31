import MSSC.DocketMove

/-! All groups of a panel use the same tape of tail and right offsets.
The tape and its length are defined even when the list of groups is empty. -/
namespace MSSC.RAM.Flow.PanelK.Design.Family
open Covering Covering.Bundle DonorK MosaicK LetterK

variable {n m s r w K J digit : Nat} {L : Spec s r}

section
variable (U : Design n m (m/K+1) w L)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)

def common : List Nat :=
  SweepK.pairs ((inner U.slot U.loc U.A L.x).map
    (rightOf Z.hk Z.a₀ (L.first U.slot) (pack U.loc) (fun E => E.val))) ++
    ([0,133*2^n] ++ SweepK.pairs ((rightList U.F U.J U.slot U.loc U.B L.y).map
      (rightOffsets Z.hk Z.b₀ (L.second U.slot) U.loc)))

theorem common_length :
    (common U Z).length =
      2*(Quota.ways (coords U.loc).length U.A * (Quota.ways s L.x)^m)+2+
      2*(Quota.ways (coords U.loc).length U.B * (Quota.ways s L.y)^m) := by
  simp only [common,List.length_append,SweepK.pairs_length,List.length_map,
    List.length_cons,List.length_nil,inner_length,rightList_length]
  omega

def movedPorts (p : Part n) (i : Nat) (g : List (Index n)) (a t z : Nat) : Ports :=
  let heads := (OrbitK.heads U.F (p.stage i).D U.J g U.ok).length
  let tails := (inner U.slot U.loc U.A L.x).length
  { startAt := a+2*heads
    a₁ := a
    b₁ := t
    z₁ := z
    a₂ := t+2*tails
    b₂ := t+2*tails+2
    z₂ := z+3*(heads*tails) }

end

variable {U : Design n m (m/K+1) w L} {p : Part n} {i : Nat} {S : U.Split p i}
    (Y : Family S) (g : List (Index n)) (hg : g ∈ U.groups p i) (ports : Ports)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)

theorem shared_eq : DocketK.shared (Y.batch g hg ports) Z = common U Z := rfl

theorem tasks_shared (ptr : List (Index n) → Ports) :
    ∀ P ∈ Y.tasks ptr, DocketK.shared P Z = common U Z := by
  intro P hP
  obtain ⟨pool,_,rfl⟩ := List.mem_map.mp hP
  exact Y.shared_eq pool.val pool.property (ptr pool.val) Z

theorem move_batch (a t z : Nat) :
    DocketK.move (Y.batch g hg ports) a t z =
      Y.batch g hg (movedPorts U p i g a t z) := rfl

end MSSC.RAM.Flow.PanelK.Design.Family
