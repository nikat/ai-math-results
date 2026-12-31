import MSSC.KronFactor

/-!
Exactness of the three matrix transforms on arbitrary word lengths.
Under the ordinary scalar pairing, cyclically rotating the factors
moves the output weights to either input axis.
-/
namespace MSSC.Kron
open Tensor
variable {p q s r n : Nat}

def pairing (f g : Word p n → Int) : Int := sum p n fun x => f x * g x

theorem pairing_transpose (M : Matrix p q) (f : Word p n → Int) (g : Word q n → Int) :
    pairing g (act M f) = pairing f (act (transpose M) g) := by
  simp only [pairing,act,← sum_left]
  rw [sum_swap q n p n]
  apply congrArg (sum p n)
  funext x
  apply congrArg (sum q n)
  funext y
  unfold entry transpose
  ac_rfl

private theorem product_mul (n : Nat) (f g : Fin n → Int) :
    product n f * product n g = product n (fun i => f i * g i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [product]
    rw [← ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    ac_rfl

namespace Factor
variable {F : Factor p q s r} {T : Tensor3 p q s}

theorem Exact.rotate (ok : F.Exact T) : F.rotate.Exact (fun j k i => T i j k) := by
  intro j k i
  dsimp only
  rw [← ok i j k]
  apply congrArg (sigma r)
  funext a
  simp only [Factor.rotate,transpose]
  ac_rfl

theorem Exact.power (ok : F.Exact T) (x : Word p n) (y : Word q n) (z : Word s n) :
    sum r n (fun a => entry F.left a x * entry F.right a y * entry F.out z a) =
      product n (fun i => T (x i) (y i) (z i)) := by
  simp only [entry,product_mul]
  rw [sum_product r n (fun i a => F.left a (x i) * F.right a (y i) * F.out (z i) a)]
  exact congrArg (product n) (funext fun i => ok (x i) (y i) (z i))

theorem contract_correct (ok : F.Exact T) (f : Word p n → Int) (g : Word q n → Int)
    (z : Word s n) : F.contract f g z = full T f g z := by
  simp only [contract,act,← sum_right,full]
  simp only [← sum_left,← sum_right]
  rw [sum_swap r n p n]
  apply congrArg (sum p n)
  funext x
  rw [sum_swap r n q n]
  apply congrArg (sum q n)
  funext y
  rw [← ok.power x y z,← sum_left]
  apply congrArg (sum r n)
  funext a
  ac_rfl

theorem pairing_rotate (F : Factor p q s r) (f : Word p n → Int)
    (g : Word q n → Int) (h : Word s n → Int) :
    pairing h (F.contract f g) = pairing f (F.rotate.contract g h) := by
  unfold contract
  rw [pairing_transpose F.out,pairing_transpose F.rotate.out]
  unfold pairing
  apply congrArg (sum r n)
  funext a
  simp only [Factor.rotate]
  ac_rfl

theorem weighted_correct (ok : F.Exact T) (f : Word p n → Int)
    (g : Word q n → Int) (h : Word s n → Int) :
    pairing h (full T f g) = pairing f (F.rotate.contract g h) ∧
    pairing h (full T f g) = pairing g (F.rotate.rotate.contract h f) := by
  rw [← funext (contract_correct ok f g)]
  have first := pairing_rotate F f g h
  exact ⟨first,first.trans (pairing_rotate F.rotate g h f)⟩

end Factor
end MSSC.Kron
