import HeapBounds.FaceSums

/-! Conditional short words on the four exposed classes. Only the
five direct observations enter the formulas for these words. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def which : Tag → Col
  | .h0 => .h0
  | .h1 => .h1
  | .h2 => .h2
  | .t0 => .t0
  | _ => .one

theorem which_tag (z : Col) : which (tag z) = z := by cases z <;> rfl

def table (s : Source) : Joint := fun _ _ z t =>
  2 * orientedSum s .rightLow .left (which z) t +
  311 * orientedSum s .restLow .rest (which z) t

def totalWeight (s : Source) := fullSize * ScoreRoll.denom * weight s

variable (hi : ItemsOk) (ho : OtherOk) (s : Source) (h : exposed s = true)
include hi ho h

theorem table_ok (z : Col) (t : Tag) :
    (table s 0 0 (tag z) t : ℝ) = totalWeight s * (projected s).eval
        (fun p => Serial.value (tag z) p.1 * Serial.value t p.2) := by
  have a : s ≠ .oriented := by intro e; subst s; contradiction
  have b : s ≠ .safe := by intro e; subst s; contradiction
  have c : isDirected s = false := by cases s <;> first | rfl | contradiction
  rw [table,which_tag,totalWeight,mul_assoc _ (weight s),mul_comm (weight s),joint s a b]
  push_cast
  rw [oriented_ok hi ho s h,oriented_ok hi ho s h]
  simp only [component,c,Bool.false_eq_true,↓reduceIte,total,ScoreRoll.source]
  ring

theorem den_eq : (den (table s) : ℝ) = totalWeight s := by
  simpa only [den,tag,Serial.value,one_mul,Dist.const,mul_one] using table_ok hi ho s h .one .unit

private theorem read_ok (k : ℕ) (hk : k ≤ 2) :
    (table s 0 0 (hTag k) .unit : ℝ) = den (table s) *
    (projected s).eval (fun t => read k t.1) := by
  have e : ∃ z, hTag k = tag z := by
    rcases k with _|(_|(_|k))
    · exact ⟨.h0,rfl⟩
    · exact ⟨.h1,rfl⟩
    · exact ⟨.h2,rfl⟩
    · omega
  obtain ⟨z,eq⟩ := e
  rw [eq,table_ok hi ho s h,← eq,hTag_eq hk,den_eq hi ho s h]
  simp only [Serial.value,mul_one]

theorem valid : Valid s (table s) := by
  have b : unexposed s = false := by cases s <;> first | rfl | contradiction
  rw [Valid,b,ite_eq_right (by decide)]
  refine ⟨read_ok hi ho s h,?_,?_⟩
  · simpa only [tag,Serial.value,mul_one,den_eq hi ho s h] using table_ok hi ho s h .t0 .unit
  · simpa only [tag,Serial.value,one_mul,den_eq hi ho s h] using table_ok hi ho s h .one .h0

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face

#print axioms HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face.valid
