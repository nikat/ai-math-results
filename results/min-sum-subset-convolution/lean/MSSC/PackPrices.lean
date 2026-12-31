import MSSC.PackJointScore
import MSSC.PackProfile

/-! Concrete integer scores for donors, left pairs, right choices
and outer kernels. No table of multinomial coefficients is needed
to score a candidate column. -/
namespace MSSC.Edition2.Binary

def donor (i j l : Nat) : Weights :=
  if i+l ≤ 0 then ⟨1,1⟩ else
    ⟨2*(i*i)+j*(i+l)+2*(l*l),4*(i*l)+j*(i+l)⟩

def left (D U V : Nat) : Weights :=
  ⟨D*D+U*D+V*D,D*D+U*V⟩

def right : Weights := ⟨2,3⟩

def kernel (i j l : Nat) : Weights :=
  if i+j+l ≤ 0 then ⟨1,1⟩ else ⟨2*(i+l)+j,j⟩

theorem donor_pos (i j l : Nat) : 0 < (donor i j l).off+(donor i j l).on := by
  unfold donor
  split
  · decide
  · dsimp
    by_cases h : 0 < i
    · have := Nat.mul_pos h h
      omega
    · have z : 0 < l := by omega
      have := Nat.mul_pos z z
      omega

theorem left_pos {D : Nat} (h : 0 < D) (U V : Nat) :
    0 < (left D U V).off+(left D U V).on := by
  have := Nat.mul_pos h h
  dsimp [left]
  omega

theorem kernel_pos (i j l : Nat) : 0 < (kernel i j l).off+(kernel i j l).on := by
  unfold kernel
  split <;> dsimp <;> omega

def donorMetric (i j l : Nat) := Weights.metric (i+j+l) (donor i j l) (donor_pos ..)
def leftMetric (w D U V : Nat) (h : 0 < D) := Weights.metric w (left D U V) (left_pos h U V)
def rightMetric (w : Nat) := Weights.metric w right (by decide)
def kernelMetric (i j l : Nat) := Weights.metric (i+j+l) (kernel i j l) (kernel_pos ..)

variable {I : Type} {S : Scope I} {i j l w D U V t : I → Nat}

theorem costs_donor (x : Reads S i) (y : Reads S j) (z : Reads S l)
    (size : Poly S.n (fun h => i h+j h+l h)) :
    Available S (fun h => i h+j h+l h) (fun h => donorMetric (i h) (j h) (l h)) := by
  apply Available.weights ((x.add y).add z) size
  · have a := ((Reads.const S 2).mul (x.mul x)).add (y.mul (x.add z))
    have b := (Reads.const S 2).mul (z.mul z)
    apply ((x.add z).ite_le (.const S 0) (.const S 1) (a.add b)).congr
    intro h
    unfold donor
    split <;> rfl
  · have a := ((Reads.const S 4).mul (x.mul z)).add (y.mul (x.add z))
    apply ((x.add z).ite_le (.const S 0) (.const S 1) a).congr
    intro h
    unfold donor
    split <;> rfl

theorem costs_left (width : Reads S w) (size : Poly S.n w)
    (d : Reads S D) (u : Reads S U) (v : Reads S V) (h : ∀ x, 0 < D x) :
    Available S w (fun x => leftMetric (w x) (D x) (U x) (V x) (h x)) :=
  Available.weights width size (((d.mul d).add (u.mul d)).add (v.mul d))
    ((d.mul d).add (u.mul v)) _

theorem costs_right (width : Reads S w) (size : Poly S.n w) :
    Available S w (fun x => rightMetric (w x)) :=
  Available.weights width size (.const _ 2) (.const _ 3) _

theorem costs_kernel (x : Reads S i) (y : Reads S j) (z : Reads S l)
    (size : Poly S.n (fun h => i h+j h+l h)) :
    Available S (fun h => i h+j h+l h) (fun h => kernelMetric (i h) (j h) (l h)) := by
  apply Available.weights ((x.add y).add z) size
  · have a := ((Reads.const S 2).mul (x.add z)).add y
    apply (((x.add y).add z).ite_le (.const S 0) (.const S 1) a).congr
    intro h
    unfold kernel
    split <;> rfl
  · apply (((x.add y).add z).ite_le (.const S 0) (.const S 1) y).congr
    intro h
    unfold kernel
    split <;> rfl

end MSSC.Edition2.Binary
