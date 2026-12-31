import MSSC.PackDonorScore

/-! Convert the four selected mean bounds to bounds on actual
record counts over nonzero addresses. The score at zero is allowed
to overestimate the number of valid objects. -/
namespace MSSC.Edition2.Binary
open Mask Site

def nonzero {t : Nat} (f : Addr t → Int) :=
  addressSum t f - f (zeroAddr t)

theorem nonzero_mono {t : Nat} {f g : Addr t → Int} (le : ∀ a, f a ≤ g a) :
    nonzero f ≤ nonzero g := by
  have h := Metric.sum_pos t (fun i => g i-f i) (fun i => Int.sub_nonneg_of_le (le i))
  rw [Suffix.sum_sub] at h
  unfold nonzero
  omega

theorem price {m t : Nat} {P : Metric m} {A : Addr t → Addr m}
    (good : P.Good A) (zero : A (zeroAddr t) = zeroAddr m)
    (v : Nat) (c : Addr m → Int) (le : ∀ a, c a*↑v ≤ P.f a) :
    2^m * (nonzero (fun i => c (A i)) * ↑v) ≤ (2^t-1)*4*P.total := by
  have h := nonzero_mono (f:=fun i => c (A i)*↑v) (g:=fun i => P.f (A i)) (fun i => le _)
  unfold nonzero at *
  rw [Suffix.sum_right,← Int.sub_mul] at h
  simp only [zero] at h ⊢
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h
    (Int.le_of_lt (Int.pow_pos (by decide)))) good

theorem word_origin {m t : Nat} (a b c d : Metric m) :
    image (w:=m) (word4 a b c d t) (zeroAddr t) = zeroAddr m := by
  rw [image,word4,act_full,unravel_offset,map,Columns.origin]

def limit (m t : Nat) (W : Weights) :=
  ((2:Int)^t-1)*4*(↑W.off+↑W.on)^m

theorem outer_record_bounds (i j l D U V t : Nat) (p : 0 < D) :
    let m := i+j+l
    let A := image (w:=m) (t:=t) (outer i j l D U V t p)
    2^m * (nonzero (fun a => pairs (donorTest i j l (A a))) * ↑(donorWeight i j l))
      ≤ limit m t (donor i j l) ∧
    2^m * (nonzero (fun a => pairs (leftTest i l (A a))) * ↑(leftWeight i j l D U V))
      ≤ limit m t (left D U V) ∧
    2^m * nonzero (fun a => pairs (rightTest (A a))) ≤ limit m t right ∧
    2^m * (nonzero (fun a => pairs (kernelTest j (A a))) * ↑(kerWeight i j l))
      ≤ limit m t (kernel i j l) := by
  obtain ⟨one,two,three,four⟩ := outer_good i j l D U V t p
  have a := price one (word_origin ..) (donorWeight i j l)
    (fun a => pairs (donorTest i j l a)) (donor_le i j l)
  have b := price two (word_origin ..) (leftWeight i j l D U V)
    (fun a => pairs (leftTest i l a)) (left_le i j l D U V)
  have c := price three (word_origin ..) 1 (fun a => pairs (rightTest a))
    (fun a => by rw [Int.natCast_one,Int.mul_one]; exact right_le a)
  have d := price four (word_origin ..) (kerWeight i j l)
    (fun a => pairs (kernelTest j a)) (kernel_le i j l)
  simp only [Int.natCast_one,Int.mul_one] at c
  simp only [donorMetric,leftMetric,rightMetric,kernelMetric,Metric.total,
    Weights.metric,Weights.total] at a b c d
  exact ⟨a,b,c,d⟩

end MSSC.Edition2.Binary
