import MSSC.PackCostMetric

/-! Concrete cost models for a prefix with prescribed colour
totals. The zero-address bounds are independent of the split. -/
namespace MSSC.Edition2.Binary
open Mask Site

structure Zone where
  i : Nat
  j : Nat
  l : Nat
  D : Nat
  U : Nat
  V : Nat
  d : 0 < D
  u : 0 < U
  v : 0 < V

namespace Zone
variable (z : Zone)

def n := z.i+z.j+z.l

def M : Cost z.n :=
  ⟨donorMetric z.i z.j z.l,fun a => pairs (donorTest z.i z.j z.l a),donorWeight z.i z.j z.l,
    Site.donor_pos ..,fun _ => pairs_nonneg _,donor_le z.i z.j z.l⟩

def L : Cost z.n :=
  ⟨leftMetric z.n z.D z.U z.V z.d,fun a => pairs (leftTest z.i z.l a),
    leftWeight z.i z.j z.l z.D z.U z.V,Site.left_pos _ _ _ _ _ _ z.d z.u z.v,
    fun _ => pairs_nonneg _,left_le z.i z.j z.l z.D z.U z.V⟩

def R : Cost z.n :=
  ⟨rightMetric z.n,fun a => pairs (rightTest a),1,by decide,
    fun _ => pairs_nonneg _,fun a => by rw [Int.natCast_one,Int.mul_one]; exact right_le a⟩

def K : Cost z.n where
  score := kernelMetric z.i z.j z.l
  records a := pairs (kernelTest z.j a)
  scale := kerWeight z.i z.j z.l
  positive := by
    unfold kerWeight
    apply Nat.mul_pos
    · by_cases h : z.i+z.l = 0
      · simp [h]
      · exact Nat.pow_pos (by omega)
    · by_cases h : z.j = 0
      · simp [h]
      · apply Nat.pow_pos
        unfold inWeight
        split <;> omega
  nonneg := fun _ => pairs_nonneg _
  bound := kernel_le z.i z.j z.l

def localMap (r : Nat) :=
  image (w:=z.n) (t:=r) (outer z.i z.j z.l z.D z.U z.V r z.d)

theorem origin (r : Nat) : z.localMap r (zeroAddr r) = zeroAddr z.n :=
  word_origin ..

theorem right_zero : z.R.records (zeroAddr z.n) ≤ ↑(2^z.n : Nat) := by
  have h := right_le (zeroAddr z.n)
  rw [Weights.score,weight_zero,Nat.sub_zero,Nat.pow_zero,Nat.mul_one] at h
  exact h

def localM (r : Nat) : Cost r :=
  z.M.special (z.localMap r) (z.origin r) (mass z.i z.j z.l) (mass_pos ..) (donor_zero ..)

def localL (r : Nat) : Cost r :=
  z.L.special (z.localMap r) (z.origin r) (mass z.i z.j z.l) (mass_pos ..)
    (Int.le_of_eq (left_zero ..))

def localR (r : Nat) : Cost r :=
  z.R.special (z.localMap r) (z.origin r) (2^z.n) (Nat.two_pow_pos _) z.right_zero

theorem totals (r : Nat) :
    let c := mass z.i z.j z.l
    2^z.n * (z.localM r).score.total ≤ (2^r-1)*4*z.M.score.total + 2^z.n*↑(c*z.M.scale : Nat) ∧
    2^z.n * (z.localL r).score.total ≤ (2^r-1)*4*z.L.score.total + 2^z.n*↑(c*z.L.scale : Nat) ∧
    2^z.n * (z.localR r).score.total ≤ (2^r-1)*4*z.R.score.total + 2^z.n*↑(2^z.n*z.R.scale : Nat) := by
  obtain ⟨a,b,c,_⟩ := outer_good z.i z.j z.l z.D z.U z.V r z.d
  exact ⟨Metric.special_le a (z.origin _) _ (Nat.mul_pos (mass_pos ..) z.M.positive),Metric.special_le b (z.origin _) _ (Nat.mul_pos (mass_pos ..) z.L.positive),
    Metric.special_le c (z.origin _) _ (Nat.mul_pos (Nat.two_pow_pos _) z.R.positive)⟩

end Zone
end MSSC.Edition2.Binary
