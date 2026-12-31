import MSSC.PackLocalScore

/-! The global matrix has a prefix of outer mask bits and one
address field for each repeated letter. The selection program
handles all products with a constant amount of extra RAM. -/
namespace MSSC.Edition2.Binary
open Mask

variable {r : Nat}

def mixed (p q s : Metric r) (i j l D U V b t : Nat) (h : 0 < D) : Nat :=
  word4 ((donorMetric i j l).pair (p.repeated b))
    ((leftMetric (i+j+l) D U V h).pair (q.repeated b))
    ((rightMetric (i+j+l)).pair (s.repeated b))
    ((kernelMetric i j l).pair ((Metric.constant r).repeated b)) t

theorem mixed_good (p q s : Metric r) (i j l D U V b t : Nat) (h : 0 < D) :
    let w := i+j+l+r*b
    let A := image (w:=w) (t:=t) (mixed p q s i j l D U V b t h)
    Metric.Good ((donorMetric i j l).pair (p.repeated b)) A ∧
    Metric.Good ((leftMetric (i+j+l) D U V h).pair (q.repeated b)) A ∧
    Metric.Good ((rightMetric (i+j+l)).pair (s.repeated b)) A ∧
    Metric.Good ((kernelMetric i j l).pair ((Metric.constant r).repeated b)) A :=
  four_guarantee ..

theorem mixed_generate (p q s : Metric r) {I : Type} {S : Scope I}
    {i j l D U V b t : I → Nat}
    (x : Reads S i) (y : Reads S j) (z : Reads S l)
    (size : Poly S.n (fun h => i h+j h+l h))
    (d : Reads S D) (u : Reads S U) (v : Reads S V) (h : ∀ x, 0 < D x)
    (copies : Reads S b) (B : Poly S.n b) (count : Reads S t) (T : Poly S.n t) :
    Scan S (fun a => ↑(mixed p q s (i a) (j a) (l a) (D a) (U a) (V a) (b a) (t a) (h a)))
      (fun a => 2^(t a+(i a+j a+l a+r*b a))) := by
  have width := (x.add y).add z
  have full := width.add ((Reads.const S r).mul copies)
  have fit := size.add ((Poly.const S.n r).mul B)
  exact four_generate full count fit T
    ((costs_donor x y z size).pair (repeated_available p copies B) width size)
    ((costs_left width size d u v h).pair (repeated_available q copies B) width size)
    ((costs_right width size).pair (repeated_available s copies B) width size)
    ((costs_kernel x y z size).pair (repeated_available (Metric.constant r) copies B) width size)

theorem mixed_bound (p q s : Metric r) (i j l D U V b t : Nat) (h : 0 < D) :
    mixed p q s i j l D U V b t h < 2^((i+j+l+r*b)*t) :=
  matrix_lt ..

theorem mixed_image (p q s : Metric r) (i j l D U V b t : Nat) (h : 0 < D) :
    let w := i+j+l+r*b
    let A := image (w:=w) (t:=t) (mixed p q s i j l D U V b t h)
    A (zeroAddr t) = zeroAddr w ∧
      ∀ x y, A (translate x y) = translate (A x) (A y) := by
  dsimp only [mixed,word4,image]
  simp only [act_full,unravel_offset,map]
  exact ⟨Columns.origin _,fun x y => Columns.additive _ x y⟩

end MSSC.Edition2.Binary
