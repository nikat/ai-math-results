import MSSC.PackBatch

/-! The data and bounds are checked once at an upper bound on the
modulus. Empty batches require no special execution rule. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle Kron FuseK DonorK GridK RingK FoldK CollectK

variable {n m t u v b c s r d w K L β k q H W V i x : Nat}
    {f g h : Table n} {ρ : Roles} {st : Mem}

variable {J M e j E digit dir rem : Nat} {R : Nat → Prop}

namespace Batch
variable (P : Batch n u v b c s w K) (Z : ScaledEngine u v b c s r K J w digit)
    {dest : Part n → Nat}

structure Normalized (β k : Nat) (f g h : Table n) (ρ : Roles) (q i H W x dir rem j L E M e : Nat)
    (R : Nat → Prop) (st : Mem) (dest : Part n → Nat) : Prop where
  sx : origin x digit ((L+β+2)^j*2^E)+8*needed Z.plan w P.m ((L+β+2)^j*2^E) ≤ P.z₁
  size : P.m < L
  he : E ≤ L
  input : M+AxisK.digits n β q ≤ (L+β+2)^e
  scaleBits : Z.δ*K*(P.m/K+1)+(P.m/K+1)+2 ≤ W
  bits : (L+β+2)^groupWidthDegree (combined w (factors Z.plan)).widthConstant j digit e ≤ W
  roles : ∀ p ∈ P.parts, p.plan.r = ρ
  whole : ∀ p ∈ P.parts, p.plan.Whole p.field
  wide : ∀ p ∈ P.parts, 2*n+2*(p.maps i).bits+7 ≤ W
  sep : 135*2^n ≤ P.startAt
  slots : ∀ p ∈ P.parts, 135*2^n ≤ dest p ∧ dest p < P.startAt
  sub : ∀ p ∈ P.parts, P.labels p ⊆ p.keys
  read : ∀ p ∈ P.parts, ∀ l ∈ P.labels p, Query P.C Z.T P.slot P.A P.B p i l (P.z p l)
  leftWeight : ∀ E ∈ P.C.parts.tails, suffixWeight (pack P.C.loc E) = P.A
  rightWeight : ∀ E ∈ P.C.parts.right, suffixWeight (pack P.C.loc E) = P.B
  cap₁ : Data W ↑(((u*v)^K*2^w)^(P.m/K+1) : Nat)
  cap₂ : Data W ↑((b^K*2^w)^(P.m/K+1) : Nat)
  leftLen : P.C.parts.heads.length*P.C.parts.tails.length ≤ 2^M
  rightLen : P.C.parts.right.length ≤ 2^M
  left : Tables P.C.parts.heads P.C.parts.tails (P.C.leftOffsets Z.hk Z.a₀)
    (P.C.tailOffsets Z.hk Z.a₀) H W x P.a₁ P.b₁ P.z₁ st
  right : Tables [()] P.C.parts.right (fun _ => (0,133*2^n))
    (rightOffsets Z.hk Z.b₀ P.C.second P.C.loc) H W x P.a₂ P.b₂ P.z₂ st
  place : Place H W x dir rem P.startAt (P.m/K+1) R st (P.normG Z st) (P.normF Z st)
    (P.normJobs Z dest β k f g h i 1)

theorem normPeak_mono {V' : Nat} (pos : 0 < V) (le : V ≤ V') :
    origin x digit V+8*needed Z.plan w P.m V ≤ origin x digit V'+8*needed Z.plan w P.m V' := by
  have log : V.log2 ≤ V'.log2 :=
    (Nat.le_log2 (by omega : V' ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) le)
  have blockLe : block digit V ≤ block digit V' :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.succ_le_succ (Nat.div_le_div_right log))
  unfold origin needed FuseK.capacity
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ blockLe) _)
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le))

theorem Normalized.run (rd : P.Normalized Z β k f g h ρ q i H W x dir rem j L E M e R st dest)
    (hn : 3 ≤ n) (level : k ≤ β) (width : AxisK.digits n β q+4 ≤ W)
    (axes : AxisK.Prepared β k q f g h ρ st)
    (axesKept : ∀ l, BundleK.axisKept n l → BundleK.fixed R l)
    (pos : 0 < V) (bound : V ≤ 2^q) (limit : V ≤ (L+β+2)^j * 2^E) (d : Nat) :
    let req := P.normJobs Z dest β k f g h i V
    SweepK.Runs Z.body H W x (x-9) V d R st rem req (P.normCharge Z j L β E+23*req.length+1) := by
  have place := place_change rd.place
    (size_eq _ _ _ _ _ _ _ _ _ _ _ 1 V) (tape_eq _ _ _ _ _ _ _ _ _ _ _ 1 V)
  have run := scaled_runs P.C Z.T P.slot P.A P.B P.parts P.labels P.z i dest Z.hk Z.one Z.ok
    Z.budget Z.hp Z.hq Z.hs Z.fits pos Z.div
    (Nat.le_trans (normPeak_mono P Z pos limit) rd.sx) rd.size rd.he limit rd.input rd.scaleBits rd.bits
    (.refl _) hn level bound width axes rd.roles rd.whole rd.wide rd.sep rd.slots axesKept
    rd.sub rd.read rd.leftWeight rd.rightWeight rd.cap₁ rd.cap₂ rd.leftLen rd.rightLen
    rd.left rd.right P.pad₁ P.pad₂ (D:=d) place
  dsimp only
  rw [P.normCharge_eq Z j L β E st,Nat.add_assoc _ _ (23*_),
    Nat.add_assoc _ _ 1]
  exact run

end Batch
end MSSC.RAM.Flow.MosaicK
