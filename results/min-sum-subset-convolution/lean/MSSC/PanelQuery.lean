import MSSC.PanelDesign

/-! Derive the tensor query from the shape of the three quota
lists and membership in the active keys of a split. -/
namespace MSSC.RAM.Flow.PanelK
open Covering Covering.Bundle DonorK GridK MosaicK LetterK Kron

variable {n m s r d w i : Nat} {L : Spec s r} {p : Part n}

namespace Design

variable {U : Design n m d w L} (S : U.Split p i)
    (g : List (Index n)) (hg : g ∈ U.groups p i)

variable (l : Join.Label n) (hl : l ∈ p.keys) (agree : U.Agrees l)

include hl agree

theorem Split.counts : (S.frame g hg).Counts l U.A U.B U.tail := by
  obtain ⟨count,quota,mem⟩ := right_data p U.F U.J U.slot U.loc l U.B L.q U.tail S.second
    S.extend S.observed S.right hl agree
  refine ⟨S.localField,count,S.action,U.x,U.y,S.valid,
    inner_mem U.F U.slot U.loc U.A L.x U.layout,?_,quota,?_⟩
  · intro y eq
    rw [←mem y eq]
    change y ∈ rightList U.F U.J U.slot U.loc U.B L.y ↔ _
    rw [rightList_exact U.F U.J U.slot U.loc U.B L.y U.layout,U.y]
  · intro y hy
    exact ((rightList_exact U.F U.J U.slot U.loc U.B L.y U.layout y).mp hy).2

theorem Split.query (mem : (S.frame g hg).key l ∈ g) :
    Query (S.frame g hg).input L.T U.slot U.A U.B p i l ((S.frame g hg).output l) := by
  have target := (PanelK.recipient p l hl).1
  obtain ⟨size,full⟩ := targets p U.slot U.loc U.A U.B (L.need+L.q) S.target S.full l.1 target
  exact (S.frame g hg).query l U.A U.B U.tail (S.counts g hg l hl agree)
    (S.geometry g hg) agree mem full size

end Design
end MSSC.RAM.Flow.PanelK
