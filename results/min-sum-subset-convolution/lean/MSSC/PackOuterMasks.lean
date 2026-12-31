import MSSC.PackPrices

/-! One RAM computation covers all four outer-prefix scores.
The widths and the left polynomial coefficients may vary with the
profile and are computed by the program itself. -/
namespace MSSC.Edition2.Binary

def outer (i j l D U V t : Nat) (h : 0 < D) : Nat :=
  word4 (donorMetric i j l) (leftMetric (i+j+l) D U V h)
    (rightMetric (i+j+l)) (kernelMetric i j l) t

theorem outer_good (i j l D U V t : Nat) (h : 0 < D) :
    let A := image (w:=i+j+l) (t:=t) (outer i j l D U V t h)
    Metric.Good (donorMetric i j l) A ∧ Metric.Good (leftMetric (i+j+l) D U V h) A ∧
      Metric.Good (rightMetric (i+j+l)) A ∧ Metric.Good (kernelMetric i j l) A :=
  four_guarantee ..

theorem outer_generate {I : Type} {S : Scope I} {i j l D U V t : I → Nat}
    (x : Reads S i) (y : Reads S j) (z : Reads S l)
    (size : Poly S.n (fun h => i h+j h+l h))
    (d : Reads S D) (u : Reads S U) (v : Reads S V) (h : ∀ x, 0 < D x)
    (count : Reads S t) (T : Poly S.n t) :
    Scan S (fun a => ↑(outer (i a) (j a) (l a) (D a) (U a) (V a) (t a) (h a)))
      (fun a => 2^(t a+(i a+j a+l a))) :=
  let width := (x.add y).add z
  four_generate width count size T (costs_donor x y z size)
    (costs_left width size d u v h) (costs_right width size) (costs_kernel x y z size)

end MSSC.Edition2.Binary
