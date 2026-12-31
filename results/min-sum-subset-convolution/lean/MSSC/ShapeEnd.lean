import MSSC.ShapeLogic
import MSSC.ShapeSentinel
import MSSC.ShapeLoop

/-! Completing a reduced tape with at most one impossible quota. -/
namespace MSSC.RAM.Flow.ShapeK
open Covering Covering.Quota

variable {n H W a b r x y N : Nat} {m t : Mem} {F C D : Index n}
  {is : List (Fin n)}

variable {p : Part n} {ps : List (Part n)} {test : Part n → Nat}
  {over bad side : Bool}


def failed (side : Bool) (C : Index n) (ps : List (Part n)) (test : Part n → Nat)
    (D : Index n) (bad : Bool) :=
  reject side (ps.any (overflow C)) (bad || ps.any (mismatch side C D test))

theorem desc_eq :
    desc side C F ps test D bad = ps.map (Part.remaining C (bitsOf F)) ++
      (if failed side C ps test D bad then [⟨[],1⟩] else []) := by
  have eq : ps.all (fun p => decide (p.positions.countP (bitsOf C) ≤ p.quota)) =
      !(ps.any (overflow C)) := by
    rw [Bool.eq_iff_iff]
    simp [overflow,List.all_eq_true,List.any_eq_false]
  unfold desc layerParts freeParts failed reject
  rw [eq]
  generalize (bad || ps.any (mismatch side C D test)) = v
  generalize ps.any (overflow C) = w
  cases side <;> cases v <;> cases w <;> rfl

theorem desc_length : (desc side C F ps test D bad).length =
    ps.length+(failed side C ps test D bad).toNat := by
  rw [desc_eq,List.length_append,List.length_map]
  cases failed side C ps test D bad <;> rfl

theorem spec_append {us vs : List Piece} (h : QuotaK.Spec m b us)
    (last : QuotaK.Spec m (b+QuotaK.cells us) vs) :
    QuotaK.Spec m b (us++vs) := by
  induction us generalizing b with
  | nil => exact last
  | cons p ps ih =>
    obtain ⟨r,q,tape,tail⟩ := h
    rw [List.cons_append,QuotaK.Spec]
    refine ⟨r,q,tape,ih tail ?_⟩
    rw [show b+3+p.weights.length+QuotaK.cells ps = b+QuotaK.cells (p::ps) by
      unfold QuotaK.cells
      rw [List.length_cons,width_cons]
      omega]
    exact last

theorem desc_spec (tape : QuotaK.Spec m b (reduced F C ps))
    (endcap : failed side C ps test D bad = true →
      m (b+QuotaK.cells (reduced F C ps)) = 0 ∧ m (b+QuotaK.cells (reduced F C ps)+1) = 1) :
    QuotaK.Spec m b ((desc side C F ps test D bad).map Part.piece) := by
  rw [desc_eq,List.map_append]
  refine spec_append tape ?_
  split
  · next h => exact ⟨(endcap h).1,(endcap h).2,by trivial,by trivial⟩
  · trivial

end MSSC.RAM.Flow.ShapeK
