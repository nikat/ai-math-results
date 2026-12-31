import MSSC.PackRefundPriceMean

/-! The three projected list counts use the very same packed matrix
as the dispatch. This includes zero address prefixes. -/
namespace MSSC.Edition2.Profile.Sample
noncomputable section
open MSSC.Edition2.Binary RAM.Flow.Butterfly Masks
variable {D : Design} (s : Sample D) (slots : List ℕ) (ok : (List.range s.n).Perm slots)
    {u : ℕ} (hu : u ≤ s.t)
include hu

theorem donor_weight :
    ((s.pattern slots ok u).weight s.localZone Join.sumPairs:ℝ) ≤
      (2^u-1)*4*(s.M * meanCost (s.localZone.localM s.r)^s.b) := by
  have good := (address_guarantee D s.hd s.N s.i s.l s.j u (hu.trans s.safe.1)).2.2.1
  apply record_mean good
  apply (s.pattern slots ok u).weight_records s.localZone Join.sumPairs
    s.outerZone.M (s.localZone.localM s.r) (fun _ h => Join.charge_donor h)
  intro a
  have h := Join.charge_donor (z:=s.localZone) (offset_lt (s.localZone.localMap s.r a))
  rw [unravel_offset] at h
  exact h

theorem left_weight :
    ((s.pattern slots ok u).weight s.localZone Join.sumLeft:ℝ) ≤
      (2^u-1)*4*(s.R * meanCost (s.localZone.localL s.r)^s.b) := by
  have good := (address_guarantee D s.hd s.N s.i s.l s.j u (hu.trans s.safe.1)).2.2.2.1
  apply record_mean good
  apply (s.pattern slots ok u).weight_records s.localZone Join.sumLeft
    s.outerZone.L (s.localZone.localL s.r) (fun _ h => Join.charge_left h)
  intro a
  have h := Join.charge_left (z:=s.localZone) (offset_lt (s.localZone.localMap s.r a))
  rw [unravel_offset] at h
  exact h

theorem right_weight :
    ((s.pattern slots ok u).weight s.localZone Join.sumRight:ℝ) ≤
      (2^u-1)*4*((5/2)^s.m * meanCost (s.localZone.localR s.r)^s.b) := by
  have good := (address_guarantee D s.hd s.N s.i s.l s.j u (hu.trans s.safe.1)).2.2.2.2.1
  have eq : meanCost s.outerZone.R = (5/2)^s.m := right_mean s.outerZone
  rw [← eq]
  apply record_mean good
  apply (s.pattern slots ok u).weight_records s.localZone Join.sumRight
    s.outerZone.R (s.localZone.localR s.r) (fun _ h => Join.charge_right h)
  intro a
  have h := Join.charge_right (z:=s.localZone) (offset_lt (s.localZone.localMap s.r a))
  rw [unravel_offset] at h
  exact h

end
end MSSC.Edition2.Profile.Sample
