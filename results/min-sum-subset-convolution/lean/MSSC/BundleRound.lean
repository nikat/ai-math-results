import MSSC.BundleReaders

/-! A single modulus contracts the number of false hits across the
whole task. No bound on an individual split's fraction is needed. -/
namespace MSSC.Covering.Bundle
open Tier Mixed ExactFilter RAM.Flow

variable {n J K i V t L : Nat} {r : Roles} (β k : Nat) (f g h : Table n)
    (ps : List (Part n))

open RAM RAM.Flow.ScoreK

variable {H W T d : Nat} {m v : Mem} {R : Nat → Prop} {code reader : Nat → Cmd}

theorem shared_eval (ok : InRange β k h) (uniform : Uniform ps r K) (ne : ps ≠ []) (hj : 0 < J)
    (len : ps.length ≤ 2^L) (smallMap : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ t)
    (fixed : Fixed (Exact.stable R) m d
      (Joint.common (genuine β k f g h ps r K :: movers β k f g h ps J))
      (J+1) (genuine β k f g h ps r K).cap)
    (first : TotalReader β k f g h ps r K J H W T code (Exact.stable R) m)
    (jobs : ReportReader β k f g h ps J H W T reader (Exact.stable R) m)
    (width : scoreWidth n β J (t+2*n+L) ≤ W) (low : 100 ≤ d) (far : Addr H W d)
    (bound : m 56 = ↑(n+β+7 : Nat)) (size : m 57 = K) :
    ∃ v l, l ≤ roundCost n β J (n+β+7) K T ∧ Eval H W (ScoreK.round J code reader) m v l ∧
      Exact.Preserve (Exact.stable R) m v ∧ 0 < v 60 ∧
      v 60 = (factors β k f g h ps r K J).prod ∧
      2 * Cells.falseHits (ExactFilter.trial (residual β f g k h) (v 60).toNat) (active ps) ≤
        (active ps).length := by
  have large := uniform.capacity_le ne
  exact ScoreK.round_eval (shiftedInputForm β f g k h r) (ready β k f g h ps ok uniform ne hj)
    large (by omega) fixed (caps β k f g h uniform len smallMap)
    (accepted β k f g h ps large first) (fun _ => readers β k f g h ps jobs)
    width low far bound size

end MSSC.Covering.Bundle
