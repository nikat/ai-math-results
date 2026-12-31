import MSSC.ArchiveControl
import MSSC.ArchiveCells
import MSSC.ArchiveFetch

/-! Both readers of a split use the same workspace and generator
pointers. The additional capacity word is fixed throughout the round. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK BundleK MountK

variable {n β k q i B j J H W d cut floor x a b z count base : Nat} {f g h : Table n}
    {v : Mem} {p : Part n} {ps : List (Part n)} {A : MountK.Plan n}
variable {G : Part n → Nat} {ρ : Roles} {cap D M C : Nat}

variable (geo : Place A ps J d cut floor b x)
include geo

theorem Place.setup (hi : i < J)
    (site : ∀ p ∈ ps, A.Site p i J B base)
    (ctrl : ∀ e ∈ controls ps A.root d b D M C, v e.1 = e.2)
    (tables : BundleK.Tables ps β k f g h q J H W (region A ps J d cut b x) v A.root)
    (cells : Cells A ps J G β k f g h v) (far : Addr H W x) :
    A.Setup ps i J B base β k q (J-1-i) H W d f g h (region A ps J d cut b x) v := by
  have npos := geo.npos
  refine ⟨by omega,site,geo.sep.apart site,Plan.read tables hi ?_,
    Plan.cap tables hi (fun p hp => (geo.cap_fixed p hp).1) (fun p hp => (cells.data p hp).1),
    geo.sep.safe site geo.safeR,geo.directory ctrl far⟩
  intro p hp
  exact ((cells.data p hp).2 i hi).2.2.2.1

theorem Place.ordered : ps.Pairwise fun p q => A.root p + 3 ≤ A.pt q := by
  apply geo.order.imp
  intro p q le
  rw [KeyK.within_eq] at le
  omega

end MSSC.RAM.Flow.ArchiveK
