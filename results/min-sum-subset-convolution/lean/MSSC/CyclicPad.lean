import MSSC.CyclicFactor

/-! Zero padding and the dual identity for a residue class. The two
operands use ordinary base-r digits. Output digits can each reach
2r-2, so their weights use value r rather than the storage index. -/
namespace MSSC.Cyclic
open Kron

variable {r d Q : Nat}

def padded (r d : Nat) (f : Fin Q → Int) (x : Word r d) : Int :=
  if h : (index x).val < Q then f ⟨(index x).val,h⟩ else 0

def embed (h : Q ≤ r^d) (i : Fin Q) : Word r d :=
  unindex ⟨i.val,Nat.lt_of_lt_of_le i.isLt h⟩

theorem index_embed (h : Q ≤ r^d) (i : Fin Q) : (index (embed h i)).val = i.val := by
  rw [embed,index_unindex]

theorem sum_padded (h : Q ≤ r^d) (f : Fin Q → Int) (g : Word r d → Int) :
    sum r d (fun x => padded r d f x * g x) = sigma Q (fun i => f i * g (embed h i)) := by
  let term (x : Word r d) (i : Fin Q) :=
    if i.val = (index x).val then f i * g x else 0
  have row (x : Word r d) : padded r d f x * g x = sigma Q (term x) := by
    unfold padded
    split
    next lt =>
      let i : Fin Q := ⟨(index x).val,lt⟩
      have off (j : Fin Q) (ne : j ≠ i) : term x j = 0 :=
        ite_eq_right (fun eq => ne (Fin.ext eq))
      rw [sigma_single i _ off]
      simp [term,i]
    next ge =>
      rw [Int.zero_mul]
      exact (sigma_eq_zero _ (fun i => ite_eq_right (by have := i.isLt; omega))).symm
  have col (i : Fin Q) : sum r d (fun x => term x i) = f i * g (embed h i) := by
    have off (x : Word r d) (ne : x ≠ embed h i) : term x i = 0 := by
      apply ite_eq_right
      intro eq
      apply ne
      have e : index x = index (embed h i) := Fin.ext (by rw [index_embed,eq])
      rw [← unindex_index x,e,unindex_index]
    rw [sum_single (embed h i) _ off]
    simp [term,index_embed]
  rw [funext row,sum_sigma r d Q term,funext col]

theorem sum_all (g : Word r d → Int) :
    sum r d g = sigma (r^d) (fun i => g (unindex i)) := by
  have e (x : Word r d) : padded r d (Q:=r^d) (fun _ => 1) x * g x = g x := by
    simp [padded,(index x).isLt]
  have all := sum_padded (Nat.le_refl (r^d)) (fun _ => 1) g
  rw [funext e] at all
  simpa [embed] using all

/-- Coefficient of X^k in the product modulo X^Q-1. -/
def convolution (f g : Fin Q → Int) (k : Fin Q) : Int :=
  sigma Q fun i => sigma Q fun j =>
    if (i.val+j.val)%Q = k.val then f i * g j else 0

def residue (r : Nat) (k : Fin Q) (z : Word (size r) d) : Int :=
  if value r z % Q = k.val then 1 else 0

def input (r d : Nat) (f : Fin Q → Int) : Grid r d := columns r d (padded r d f)

def transformed (r d : Nat) (f g : Fin Q → Int) :=
  (factor r).execute d (input r d f) (input r d g)

theorem residue_sum (h : Q ≤ r^d) (f g : Fin Q → Int) (k : Fin Q) :
    sum (size r) d (fun z =>
      read (size r) d (transformed r d f g).1 z * residue r k z) =
      (scale (degree r))^d * convolution f g k := by
  unfold transformed input
  rw [execute_weighted]
  apply congrArg ((scale (degree r))^d * ·)
  have inner (x : Word r d) :
      sum r d (fun y => padded r d f x * padded r d g y * residue r k (plus x y)) =
        padded r d f x * sigma Q (fun j => g j * residue r k (plus x (embed h j))) := by
    simp only [Int.mul_assoc,sum_left]
    rw [sum_padded h g]
  rw [funext inner,sum_padded h f]
  unfold convolution
  apply congrArg (sigma Q)
  funext i
  rw [←sigma_left]
  apply congrArg (sigma Q)
  funext j
  simp only [residue,value_plus,index_embed]
  split <;> simp

end MSSC.Cyclic
