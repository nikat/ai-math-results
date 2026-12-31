import MSSC.ArchiveImage
import MSSC.ArchiveCost
import MSSC.ArchiveOffset
import MSSC.MountLinked

/-! Compute the required correction space and the score denominator
from the split data alone. No access to the signed tables is needed. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ExactFilter Mixed LetterK MosaicK PanelK PanelK.Design
open RingK FoldK FuseK ScoreK BundleK

variable {n s r w K N digit β k cap J H W T t₀ d cut floor x b dir e i : Nat}
    {L : Spec s r} {ps : List (Part n)} {ρ : Roles} {f g h : Table n}
    {A : MountK.Plan n} {G : Part n → Nat} {v : Mem}

def volume (ps : List (Part n)) (i : Nat) := (ps.map fun p => capacity p i).sum

def quotaFor (ps : List (Part n)) (J cap i : Nat) :=
  PayK.reportReserve J cap i (volume ps i)

def denominator (ps : List (Part n)) (J cap : Nat) :=
  max 1 (cap*(active ps).length) * ((List.range J).map fun i => max 1 (volume ps i)).prod

theorem volume_eq (β k : Nat) (f g h : Table n) (ps : List (Part n)) (i : Nat) :
    volume ps i = (pool β k f g h ps i).cap := by
  rw [volume,cap_pool]
  exact congrArg List.sum (List.map_congr_left (fun p _ => capacity_eq p β k f g h i))

theorem denominator_eq (β k : Nat) (f g h : Table n) (ρ : Roles) (ps : List (Part n)) (J cap : Nat) :
    denominator ps J cap =
      Joint.common (genuine β k f g h ps ρ cap :: movers β k f g h ps J) := by
  simp only [denominator,Joint.common,List.map_cons,List.prod_cons,movers,List.map_map,
    Function.comp_def,Joint.den,volume_eq β k f g h]
  rfl

noncomputable def layout (ps : List (Part n)) (d J cap : Nat) :=
  plan ps d J (reserve J (quotaFor ps J cap))

def limit (ps : List (Part n)) (d J cap : Nat) :=
  bottom ps d J (reserve J (quotaFor ps J cap))

theorem banks (ps : List (Part n)) (d J : Nat) (nd : ps.Nodup) :
    Banks ps J d (top ps d J) (gen ps d J) :=
  ⟨fun _ hp => gen_range ps d J nd hp,gen_order ps d J nd⟩

end MSSC.RAM.Flow.ArchiveK
