import MSSC.KronSums

/-! Input axes are p and q, the output axis is s, and the inner
coordinate a indexes a rank term. -/
namespace MSSC.Kron

structure Factor (p q s r : Nat) where
  left : Matrix p r
  right : Matrix q r
  out : Matrix r s

abbrev Tensor3 (p q s : Nat) := Fin p → Fin q → Fin s → Int

namespace Factor
variable {p q s r n : Nat}

def Exact (F : Factor p q s r) (T : Tensor3 p q s) : Prop :=
  ∀ i j k, sigma r (fun a => F.left a i * F.right a j * F.out k a) = T i j k

def contract (F : Factor p q s r) (f : Word p n → Int) (g : Word q n → Int) (z : Word s n) :=
  act F.out (fun a => act F.left f a * act F.right g a) z

def full (T : Tensor3 p q s) (f : Word p n → Int) (g : Word q n → Int) (z : Word s n) :=
  sum p n fun x => sum q n fun y =>
    f x * g y * Tensor.product n (fun i => T (x i) (y i) (z i))

def rotate (F : Factor p q s r) : Factor q s p r :=
  ⟨F.right,transpose F.out,transpose F.left⟩

end Factor
end MSSC.Kron
