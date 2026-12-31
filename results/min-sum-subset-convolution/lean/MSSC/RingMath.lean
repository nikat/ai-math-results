import MSSC.CyclicResidue
import MSSC.KronExact

/-! An integral factorization also contracts arrays of signed cyclic
coefficients. A single contraction covers all residues at once. -/
namespace MSSC.Kron.Factor
variable {p q s r n Q : Nat} {F : Factor p q s r} {T : Tensor3 p q s}

def ringContract (F : Factor p q s r) (f : Word p n → Fin Q → Int)
    (g : Word q n → Fin Q → Int) (z : Word s n) (k : Fin Q) : Int :=
  act F.out (fun a => Cyclic.convolution (fun i => act F.left (fun x => f x i) a)
    (fun j => act F.right (fun y => g y j) a) k) z

theorem ringContract_correct (ok : F.Exact T) (f : Word p n → Fin Q → Int)
    (g : Word q n → Fin Q → Int) (z : Word s n) (k : Fin Q) :
    F.ringContract f g z k =
      sum p n (fun x => sum q n (fun y => Cyclic.convolution (f x) (g y) k *
        Tensor.product n (fun i => T (x i) (y i) (z i)))) := by
  simp only [ringContract,act,Cyclic.convolution,← sigma_right,sum_sigma]
  apply congrArg (sigma Q)
  funext i
  apply congrArg (sigma Q)
  funext j
  by_cases hit : (i.val+j.val)%Q = k.val
  · simp only [ite_eq_left hit]
    exact contract_correct ok (fun x => f x i) (fun y => g y j) z
  · simp only [ite_eq_right hit,Int.zero_mul]
    rw [sum_eq_zero _ (fun _ => rfl)]
    exact (sum_eq_zero _ fun _ => sum_eq_zero _ fun _ => rfl).symm

theorem ringContract_match (ok : F.Exact T) (pos : 0 < Q)
    (xs : Word p n → List (Int × Int)) (ys : Word q n → List (Int × Int))
    (z : Word s n) (u : Int) :
    F.ringContract (fun x => Cyclic.histogram pos (xs x))
        (fun y => Cyclic.histogram pos (ys y)) z (Cyclic.key pos u) =
      sum p n (fun x => sum q n (fun y => Cyclic.matched Q (xs x) (ys y) u *
        Tensor.product n (fun i => T (x i) (y i) (z i)))) := by
  simp only [ringContract_correct ok,Cyclic.histogram_match]

end MSSC.Kron.Factor
