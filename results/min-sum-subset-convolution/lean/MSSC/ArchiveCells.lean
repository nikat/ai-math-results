import MSSC.ArchiveNeed
import MSSC.ArchiveFrame
import MSSC.ArchiveBasis
import MSSC.ArchiveRead

/-! All stages of all moving readers use a common set of generators
and controls. These are independent of the trial modulus. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK BundleK MountK

variable {n β k q i B j J H W d cut floor x a b z count base : Nat} {f g h : Table n}
    {v : Mem} {p : Part n} {ps : List (Part n)} {A : MountK.Plan n}
variable {G : Part n → Nat} {ρ : Roles} {cap D M C : Nat}

structure Banks (ps : List (Part n)) (J d cut : Nat)
    (G : Part n → Nat) : Prop where
  span : ∀ p ∈ ps, d+1+ps.length ≤ G p ∧ G p+(bases p J).length ≤ cut
  order : ps.Pairwise fun p q => G p+(bases p J).length ≤ G q

structure Cells (A : MountK.Plan n) (ps : List (Part n)) (J : Nat)
    (G : Part n → Nat) (β k : Nat) (f g h : Table n) (v : Mem) : Prop where
  all : ∀ p ∈ ps, QuotaK.Tape v (G p) (bases p J)
  data : ∀ p ∈ ps, v (A.root p-6) = ↑(p.plan.capacity p.field * p.keys.length : Nat) ∧
    ∀ i < J, QuotaK.Tape v (A.root p+1) (ShiftK.dataWords (p.stage i)) ∧
      params v (A.root p) (J-1-i) (basisPtr p (G p) i) (p.maps i).bits (A.work p)
        (p.pool β k f g h i).cap

variable (geo : Place A ps J d cut floor b x)
include geo

theorem Place.tables (banks : Banks ps J d cut G) (cells : Cells A ps J G β k f g h v)
    (inputs : AxisK.Prepared β k q f g h ρ v) (same : ∀ p ∈ ps, p.plan.r = ρ)
    (gap : ∀ p ∈ ps, ∀ i < J, A.work p+2^(p.maps i).bits ≤ A.setup p J)
    (last : Addr H W x) :
    BundleK.Tables ps β k f g h q J H W (region A ps J d cut b x) v A.root := by
  intro p hp i hi
  obtain ⟨lo,high⟩ := banks.span p hp
  obtain ⟨gen,endAt⟩ := basisPtr_bounds p J (G p) i hi
  obtain ⟨src,par⟩ := (cells.data p hp).2 i hi
  have start := geo.start
  have pt := geo.index p hp
  have room := geo.room p hp
  have size := gap p hp i hi
  refine ⟨_,_,?_,src,bases_tape p J _ (cells.all p hp) i hi,par,by omega,by omega,?_,
    last.down ?_,geo.need hp hi (by omega) (by omega),geo.protect hp size⟩
  · rw [same p hp]; exact inputs
  · unfold Plan.setup offset at size
    unfold offset
    omega
  · change KeyK.within p.plan (A.root p) ≤ x
    have := geo.high p hp
    have := geo.next
    have := geo.last
    have := geo.before
    have := geo.first
    omega

end MSSC.RAM.Flow.ArchiveK
