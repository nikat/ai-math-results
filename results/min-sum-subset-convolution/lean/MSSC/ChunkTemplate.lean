import MSSC.ChunkSpace
import MSSC.MountStage

/-! The installed directory uses the zero-reserve header. Each split
also has enough space for its own bounded report buffer, at the same
addresses and with the same source index as the blank packet. -/
namespace MSSC.RAM.Flow

namespace ChunkK
open Covering Covering.Bundle

variable {n : Nat} (ps : List (Part n))

structure Template (β k : Nat) (f g h : Table n) (q i j J H W d x y a b : Nat)
    (R : Nat → Prop) (v : Mem) (ws : List (Nat × Nat))
    (U S : Nat → Prop) (w : Mem) (root base work : Part n → Nat)
    (labels : Part n → List (Join.Label n)) (r : Nat) : Prop where
  lay : SweepK.Layout ps β k f g h q i 0 j J H W d x y a b R v ws U S w
    root base work labels r
  ready : ∀ p ∈ ps, ∃ a' I, SweepK.Blank p β k f g h q i 0 j J I H W S w (root p)
    a' (work p) (base p) (labels p) (SweepK.slots ps base labels) ∧
    PayK.reservedLimit n (work p) (2^(p.maps i).bits) (labels p).length
      (storage n (labels p).length) ≤ root p-ScoreK.offset (I-1)-3

end ChunkK

namespace MountK.Plan
open Covering Covering.Bundle LetterK PanelK PanelK.Design

variable {n β k q i j J H W d x a b z base : Nat} {f g h : Table n}
    {R : Nat → Prop} {v : Mem} {p : Part n} {ps : List (Part n)} {A : Plan n}
    {m s r w K N digit quota : Nat} {L : Spec s r}
    {D : Design n m (m/K+1) w L} {C : D.Split p i} {F : Series C quota}
    {Z : MosaicK.Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length)
      s r K N w digit}
    {degree E e : Nat} {ρ : Roles}

local notation "data" => F.cells Z A.target z base
local notation "jobs" => List.length (F.allTasks Series.emptyPorts)

theorem Stage.template
    (stage : A.Stage F Z ps β k q j J 0 H W d x a b z base degree E e f g h ρ R v)
    (space : ∀ p ∈ ps, A.Site p i J (ChunkK.storage n (A.keys p).length) base) :
    ChunkK.Template ps β k f g h q i j J H W d x (x-9) a b R v
      (A.state ps i J 0 d x jobs base data)
      (A.live ps i J 0 d x jobs base data R) (A.stable ps i J 0 R)
      (A.updated ps i J 0 d x jobs base data v) A.root A.pt A.work A.keys jobs := by
  refine ⟨stage.layout,?_⟩
  intro p hp
  obtain ⟨a',blank⟩ := stage.sources.blank stage.stored p hp
  exact ⟨a',J+1,blank,(space p hp).room⟩

end MountK.Plan
end MSSC.RAM.Flow
