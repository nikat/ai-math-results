import MSSC.Kronecker

/-! Linearity, exchange of the order of summation and factorization
of a product over the coordinates of a finite word. -/
namespace MSSC.Kron

private theorem sigma_succ (p : Nat) (f : Fin (p+1) → Int) :
    sigma (p+1) f = f 0 + sigma p (fun i => f i.succ) := by
  rw [sigma,List.ofFn_succ,List.sum_cons]
  rfl

private theorem sigma_zero (p : Nat) : sigma p (fun _ => 0) = 0 := by
  induction p with
  | zero => rfl
  | succ p ih => rw [sigma_succ,ih,Int.add_zero]

theorem sigma_left (p : Nat) (c : Int) (f : Fin p → Int) :
    sigma p (fun a => c * f a) = c * sigma p f := by
  induction p with
  | zero => simp [sigma]
  | succ p ih => rw [sigma_succ,sigma_succ,ih,Int.mul_add]

theorem sigma_right (p : Nat) (c : Int) (f : Fin p → Int) :
    sigma p (fun a => f a * c) = sigma p f * c := by
  simp only [Int.mul_comm _ c,sigma_left]

theorem sigma_add (p : Nat) (f g : Fin p → Int) :
    sigma p (fun a => f a + g a) = sigma p f + sigma p g := by
  induction p with
  | zero => rfl
  | succ p ih =>
    simp only [sigma_succ,ih]
    ac_rfl

theorem sigma_swap (p q : Nat) (f : Fin p → Fin q → Int) :
    sigma p (fun a => sigma q (f a)) = sigma q (fun b => sigma p (fun a => f a b)) := by
  induction p with
  | zero => exact (sigma_zero q).symm
  | succ p ih =>
    simp only [sigma_succ,sigma_add]
    rw [ih (fun i => f i.succ)]

theorem sum_left (p n : Nat) (c : Int) (f : Word p n → Int) :
    sum p n (fun a => c * f a) = c * sum p n f := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih,sigma_left]

theorem sum_right (p n : Nat) (c : Int) (f : Word p n → Int) :
    sum p n (fun a => f a * c) = sum p n f * c := by
  simp only [Int.mul_comm _ c,sum_left]

theorem sum_add (p n : Nat) (f g : Word p n → Int) :
    sum p n (fun a => f a + g a) = sum p n f + sum p n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sum,ih,sigma_add]

theorem sum_sigma (p n q : Nat) (f : Word p n → Fin q → Int) :
    sum p n (fun a => sigma q (f a)) = sigma q (fun b => sum p n (fun a => f a b)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum,ih]
    rw [sigma_swap p q]

theorem sum_swap (p n q m : Nat) (f : Word p n → Word q m → Int) :
    sum p n (fun a => sum q m (f a)) = sum q m (fun b => sum p n (fun a => f a b)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum,ih]
    rw [sum_sigma q m p]

theorem sum_product (p n : Nat) (f : Fin n → Fin p → Int) :
    sum p n (fun w => Tensor.product n (fun i => f i (w i))) =
      Tensor.product n (fun i => sigma p (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sum,Tensor.product,snoc_cast,snoc_last,sum_right,sigma_left]
    rw [ih (fun i => f i.castSucc)]

end MSSC.Kron
