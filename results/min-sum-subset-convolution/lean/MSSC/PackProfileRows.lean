import MSSC.PackRowPrice
import MSSC.PackRowBatches

/-! Specialize the row, preimage and batch bounds directly to the
matrix generated from the integer profile on each prefix of addresses. -/
namespace MSSC.Edition2.Profile.Sample
open MSSC.Edition2.Binary Masks.Outer Covering.Quota
variable {D : Design} (s : Sample D)

def code := addressWord D s.hd s.N s.i s.l s.j
def frame (u j : ℕ) := Masks.Outer.frame s.outerZone (s.r*s.b) s.code u j
def rowCountAt (u : ℕ) := rows s.outerZone (s.r*s.b) s.code u
def batchCount (u : ℕ) := batches s.outerZone (s.r*s.b) s.code u (s.b*s.saved)
def rowLoss := 1+4*(s.m+2)^6

theorem fourth {u : ℕ} (hu : u ≤ s.t) :
    s.outerZone.K.Charge (Cost.constant s.r) s.b (MSSC.Edition2.Binary.image (t:=u) s.code) :=
  (address_guarantee D s.hd s.N s.i s.l s.j u (hu.trans s.safe.1)).2.2.2.2.2

theorem B_eq : ways s.outerZone.n s.outerZone.j = s.B := by
  change ways (s.I+s.J+s.Z) s.J = ways (s.J+(s.I+s.Z)) s.J
  rw [Nat.add_comm s.I s.J,Nat.add_assoc]

theorem row_budget {u : ℕ} (hu : u ≤ s.t) :
    s.rowCountAt u ≤ s.rowLoss*s.B*2^(s.a-u) := by
  rw [← s.B_eq]
  exact row_bound _ _ _ _ _ (s.fourth hu) (hu.trans s.safe.2.1)

theorem visit_budget {u : ℕ} (hu : u ≤ s.t) :
    s.rowCountAt u * 2^u ≤ s.rowLoss*s.B*2^s.a := by
  have h := Nat.mul_le_mul_right (2^u) (s.row_budget hu)
  rwa [Nat.mul_assoc,← Nat.pow_add,Nat.sub_add_cancel (hu.trans s.safe.2.1)] at h

theorem batch_budget {u : ℕ} (hu : u ≤ s.t) :
    s.batchCount u ≤ (1+s.rowLoss)*s.B*2^(s.a-u-s.b*s.saved) := by
  have h := s.row_budget hu
  rw [← s.B_eq] at h ⊢
  exact batch_of_rows _ _ _ _ _ h

theorem last_batches : s.batchCount s.t ≤ (1+s.rowLoss)*s.B*2^s.loose :=
  s.batch_budget le_rfl

end MSSC.Edition2.Profile.Sample
