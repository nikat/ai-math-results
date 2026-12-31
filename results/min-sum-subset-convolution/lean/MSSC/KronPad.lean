import MSSC.KronReindex
import MSSC.KronIndex
import MSSC.KronFactor

/-! Pad to the length of a whole number of tensor blocks. The new
coordinates use a fixed entry equal to one. Arrays are extended by
zero, testing membership in the image by a comparison of indices. -/
namespace MSSC.Kron
open Tensor
variable {p q s m n : Nat}

def pad (_h : m ≤ n) (a : Fin p) (x : Word p m) : Word p n :=
  fun i => if hi : i.val < m then x ⟨i.val,hi⟩ else a

def trim (h : m ≤ n) (x : Word p n) : Word p m := fun i => x (i.castLE h)

theorem trim_pad (h : m ≤ n) (a : Fin p) (x : Word p m) :
    trim h (pad h a x) = x := by
  funext i
  rw [trim,pad,dite_eq_left (by rw [Fin.val_castLE]; exact i.isLt)]
  rfl

def extend (h : m ≤ n) (a : Fin p) (f : Word p m → Int) (x : Word p n) : Int :=
  let y := trim h x
  if index (pad h a y) = index x then f y else 0

theorem extend_pad (h : m ≤ n) (a : Fin p) (f : Word p m → Int) (x : Word p m) :
    extend h a f (pad h a x) = f x := by
  simp [extend,trim_pad]

theorem extend_bound (h : m ≤ n) (a : Fin p) (f : Word p m → Int) {B : Nat}
    (hf : ∀ x, (f x).natAbs ≤ B) (x : Word p n) : (extend h a f x).natAbs ≤ B := by
  simp only [extend]
  split
  · exact hf _
  · exact Nat.zero_le _

private theorem index_eq {x y : Word p n} (h : index x = index y) : x = y := by
  rw [← unindex_index x,h,unindex_index]

theorem sum_extend (h : m ≤ n) (a : Fin p) (f : Word p m → Int) (g : Word p n → Int) :
    sum p n (fun x => extend h a f x * g x) =
      sum p m (fun y => f y * g (pad h a y)) := by
  let term (x : Word p n) (y : Word p m) :=
    if index (pad h a y) = index x then f y * g x else 0
  have rows (x : Word p n) : sum p m (term x) = extend h a f x * g x := by
    have off (y : Word p m) (ne : y ≠ trim h x) : term x y = 0 := by
      apply ite_eq_right
      intro eq
      exact ne (by rw [← index_eq eq,trim_pad])
    rw [sum_single _ _ off]
    simp only [term,extend]
    split <;> simp
  have cols (y : Word p m) : sum p n (fun x => term x y) = f y * g (pad h a y) := by
    have off (x : Word p n) (ne : x ≠ pad h a y) : term x y = 0 :=
      ite_eq_right fun eq => ne (index_eq eq.symm)
    rw [sum_single _ _ off]
    simp [term]
  rw [← funext rows,sum_swap p n p m term,funext cols]

private theorem prod_one (n : Nat) : product n (fun _ => 1) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [product,ih,Int.mul_one]

theorem product_pad {T : Tensor3 p q s} {a : Fin p} {b : Fin q} {c : Fin s}
    (one : T a b c = 1) (h : m ≤ n) (x : Word p m) (y : Word q m) (z : Word s m) :
    product n (fun i => T (pad h a x i) (pad h b y i) (pad h c z i)) =
      product m (fun i => T (x i) (y i) (z i)) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [product_add m k]
  simp only [pad,Fin.val_castAdd,Fin.val_natAdd,dite_eq_left (Fin.isLt _),
    dite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),one,prod_one,Int.mul_one]

theorem full_pad {T : Tensor3 p q s} {a : Fin p} {b : Fin q} {c : Fin s}
    (one : T a b c = 1) (h : m ≤ n) (f : Word p m → Int) (g : Word q m → Int)
    (z : Word s m) :
    Factor.full T (extend h a f) (extend h b g) (pad h c z) = Factor.full T f g z := by
  simp only [Factor.full,Int.mul_assoc,sum_left,sum_extend,product_pad one]

end MSSC.Kron
