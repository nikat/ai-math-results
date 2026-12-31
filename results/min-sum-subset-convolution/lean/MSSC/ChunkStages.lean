import MSSC.ChunkPrice
import MSSC.ChunkTrial

/-! The report bound enters only the running time. Every workspace
is sized from the local label count and the input dimension. -/
namespace MSSC.RAM.Flow.ChunkK
open MosaicK Covering Covering.Bundle Kron FuseK DonorK GridK RingK FoldK CollectK

variable {n m t u v b c s r d w K L β k q H W V i x : Nat}
    {f g h : Table n} {ρ : Roles} {st : Mem}

variable {J M e j E digit dir rem : Nat} {R : Nat → Prop}

open ExactFilter Mixed
variable {cap rounds T t₀ : Nat} {view : Mem} {ps : List (Part n)}
  (Z : Engine u v b c s r K J w digit)

def stages (ps : List (Part n)) (β k : Nat) (f g h : Table n) (ρ : Roles)
    (cap rounds H W T t₀ : Nat) (R : Nat → Prop) (view : Mem) :=
  let q := ScoreK.trialBits n β rounds
  let j := 24*rounds+1
  ∀ i, i < rounds →
    let E := min cap.log2 (bitWidth rounds cap*(i+1))
    let B := PayK.reportReserve rounds cap i (pool β k f g h ps i).cap
    ∃ (tasks : List (Batch n u v b c s w K)), ∃ d x a b ws U S st root pt work keys dir,
      let region := SweepK.Avoid U (SweepK.slots ps pt keys)
      Template ps β k f g h q i (rounds-1-i) rounds H W d x (x-9) a b
        R view ws U S st root pt work keys tasks.length ∧
      AxisK.Prepared β k q f g h ρ st ∧
      (∀ l, BundleK.axisKept n l → BundleK.fixed region l) ∧
      (tasks.flatMap fun P => P.parts.flatMap fun t =>
        (P.labels t).map fun l => (t,l)).Perm (ps.flatMap fun t => (keys t).map fun l => (t,l)) ∧
      (∀ P rest, (P::rest) <:+ tasks → ∃ M e,
        P.Static Z β k f g h ρ q i H W x dir (rest.length+1) j n E M e region st (slotOf pt keys)) ∧
      (tasks.map fun P => P.charge Z j n β E).sum + 23*(active ps).length +
        8*tasks.length + 8*ws.length + 26 + (budget ps i (AxisK.digits n β q) t₀ B + 70*ps.length) ≤ T

end MSSC.RAM.Flow.ChunkK
