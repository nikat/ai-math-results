import HeapBounds.FaceData
import HeapBounds.SourceProd
import HeapBounds.FreeFold

/-! Clear the three histogram denominators simultaneously. Each
orientation uses the focused observation on one side and the ordinary
observation on the other. -/
namespace HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
open Boundary TermCheck.PrefixData
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

def other : ScoreRoll.Kind → ℤ
  | .left => Hist.size .right * (Hist.size .rest : ℤ)
  | .rightLow => Hist.size .left * (Hist.size .rest : ℤ)
  | _ => Hist.size .left * (Hist.size .right : ℤ)

def fullSize : ℝ := Hist.size .left * (Hist.size .right : ℝ) * Hist.size .rest

theorem size_eq (c : ScoreRoll.Kind) :
    (other c : ℝ) * Hist.size (ScoreRoll.group c) = fullSize := by
  cases c <;> simp only [other,ScoreRoll.group,fullSize,Int.cast_mul,Int.cast_natCast] <;> ring

def OtherOk := ∀ (c : ScoreRoll.Kind) (i a : ℕ), i ≤ 10 → a ≤ 2 → ∀ z : Tag,
    (ScoreRoll.table c i a z : ℝ) =
      ScoreRoll.denom * ScoreRoll.source c i (advance (Serial.value z) a)

theorem base_ok (ho : OtherOk) (c : ScoreRoll.Kind) (i : ℕ) (hi : i ≤ 10) (t : Tag) :
    (ScoreRoll.table c i 0 t : ℝ) =
      ScoreRoll.denom * ScoreRoll.source c i (Serial.value t) := ho c i 0 hi (by decide) t

def ItemsOk := ∀ (s : Source), exposed s = true → ∀ (c : ScoreRoll.Kind) (i : ℕ),
    i ≤ 10 → ∀ (z : Col), (items s c i z : ℝ) =
      Hist.size (ScoreRoll.group c) * ScoreRoll.source c i (focus s (Serial.value (tag z)))

def orientedSum (s : Source) (d e : ScoreRoll.Kind) (z : Col) (t : Tag) :=
  Free.fold s fun i j =>
    other d * items s d i z * ScoreRoll.table e j 0 t +
    other e * ScoreRoll.table d i 0 t * items s e j z

def total (s : Source) (d e : ScoreRoll.Kind) (f g : S31 → ℝ) :=
  ∑ i ∈ Finset.range 11, ∑ j ∈ Finset.range 11,
    if keep s i j then
      ScoreRoll.source d i (focus s f) * ScoreRoll.source e j g +
      ScoreRoll.source d i g * ScoreRoll.source e j (focus s f)
    else 0

theorem oriented_ok (hi : ItemsOk) (ho : OtherOk) (s : Source) (h : exposed s = true)
    (d e : ScoreRoll.Kind) (z : Col) (t : Tag) :
    (orientedSum s d e z t : ℝ) = fullSize * ScoreRoll.denom *
      total s d e (Serial.value (tag z)) (Serial.value t) := by
  rw [orientedSum,Free.fold_eq,total,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi' => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj' => ?_
  have i' : i ≤ 10 := Nat.le_of_lt_succ (Finset.mem_range.mp hi')
  have j' : j ≤ 10 := Nat.le_of_lt_succ (Finset.mem_range.mp hj')
  split
  · push_cast
    rw [hi s h d i i' z,hi s h e j j' z,base_ok ho e j j',base_ok ho d i i']
    rw [mul_add,← size_eq d]
    conv_rhs =>
      rhs
      rw [size_eq d,← size_eq e]
    ring
  · exact (mul_zero _).symm

end
end HeapBounds.Truncation.Concrete.Count.Serial.Edge.Face
