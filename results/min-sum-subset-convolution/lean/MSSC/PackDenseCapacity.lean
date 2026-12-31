import MSSC.PackDenseSupply
import MSSC.PackLowerBound

/-! A readable high-water mark computed from a sparse call. All
addresses are on the bank's own heap scale. -/
namespace MSSC.Edition2
open CyclicBank RAM.Flow.MosaicK RAM.Flow

theorem Reads.log_poly {I : Type} {S : Scope I} {v : I → Nat} (h : Reads S v) :
    Poly S.n (fun i => (v i).log2) :=
  h.bits_poly.le fun _ => Gauss.log_le (Significant.bits_lt _)

namespace Sparse

variable {a b c K J digit : Nat} {I : Type} {S : Scope I} {f : I → Task a b}
    {Z : CyclicBank.Plan a b c K J digit}

def limit (_Z : CyclicBank.Plan a b c K J digit) (p : Task a b) :=
  p.base + footprint digit J K p + 1

namespace Supply
variable (h : Supply S f)
include h

theorem charged (digit J : Nat) :
    Reads S (fun i => CyclicBank.charged digit J (f i)) := by
  have d : Reads S (fun i => depth (f i)) :=
    (((h.low.add h.high).add h.count).add (.const _ 1))
  have e := (h.low.add h.high).add (d.div (.const _ digit))
  have cap := h.dim.add (h.small.le (b:=fun i => depth (f i)/digit) fun _ => Nat.div_le_self ..)
  exact ((Reads.const _ 2).power e cap).mul
    ((Reads.const _ J).power h.count (h.small.le fun _ => by unfold depth;omega))

theorem limit (Z : CyclicBank.Plan a b c K J digit) :
    Reads S (fun i => Sparse.limit Z (f i)) := by
  have d : Reads S (fun i => depth (f i)) :=
    (((h.low.add h.high).add h.count).add (.const _ 1))
  have m := ((d.add (.const _ 0)).add (.const _ 2)).power
    (.const _ (FoldK.workDegree 0 digit)) (Poly.const _ _)
  exact (h.base.add ((m.add (.const _ (8*J^K))).mul (h.charged digit J))).add (.const _ 1)

end Supply
end Sparse
namespace Dense.Parcel
open Block Sparse
variable {m d r : Nat} {p : Sheet m d r} {c K J digit : Nat}
    (Z : CyclicBank.Plan p.A p.B c K J digit) (w : Parcel p)

theorem room {lo : Nat} (reg : 80 ≤ lo) (high : Nat) (X Y : Feed) :
    Room Z (w.job lo high X Y) lo (limit Z (w.job lo high X Y)) := by
  refine ⟨reg,Nat.le_refl _,?_,?_,Nat.lt_succ_self _⟩
  · simp only [job,x_length,Nat.le_refl]
  · simp only [job,y_length,Nat.le_refl]

end Dense.Parcel
end MSSC.Edition2
