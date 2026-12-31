import MSSC.CyclicInterp
import MSSC.KronSafety

/-! An integer tensor for one base-r digit. Multiplication of polynomials
of degree below r uses 2r-1 evaluation nodes. The output is scaled by
a fixed positive integer. Taking a tensor power keeps the digit sums
separate, so there is no carry propagation inside the transforms. -/
namespace MSSC.Cyclic
open Kron

def degree (r : Nat) := 2*(r-1)
def size (r : Nat) := degree r+1

def digit (r : Nat) : Tensor3 r r (size r) := fun i j k =>
  if i.val+j.val = k.val then scale (degree r) else 0

def factor (r : Nat) : Factor r r (size r) (size r) where
  left h i := (h.val : Int)^i.val
  right h j := (h.val : Int)^j.val
  out k h := coeff (degree r) h.val k.val

private theorem sigma_range (n : Nat) (f : Nat → Int) :
    sigma n (fun i => f i.val) = ((List.range n).map f).sum := by
  unfold sigma
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_range]

theorem factor_exact (r : Nat) : (factor r).Exact (digit r) := by
  intro i j k
  have valid : i.val+j.val ≤ degree r := by unfold degree; omega
  have le : k.val ≤ degree r := Nat.le_of_lt_succ k.isLt
  rw [digit,← interp (degree r) (i.val+j.val) k.val valid le,←sigma_range]
  apply congrArg (sigma (size r))
  funext h
  simp only [factor,Int.pow_add]
  ac_rfl

variable {r d : Nat}

/-- Each output letter may be larger than r-1. -/
def plus (x y : Word r d) : Word (size r) d := fun i =>
  ⟨(x i).val+(y i).val,by unfold size degree; have := (x i).isLt; have := (y i).isLt; omega⟩

/-- Read a word using radix r, independently of its alphabet size. -/
def value (r : Nat) : {s d : Nat} → Word s d → Nat
  | _,0,_ => 0
  | _,d+1,z => r*value r (fun i : Fin d => z i.castSucc) + (z (Fin.last d)).val

theorem value_plus (x y : Word r d) :
    value r (plus x y) = (index x).val + (index y).val := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let u : Word r d := fun i => x i.castSucc
    let v : Word r d := fun i => y i.castSucc
    change r * value r (plus u v) + ((x (Fin.last d)).val + (y (Fin.last d)).val) =
      (r*(index u).val + (x (Fin.last d)).val) + (r*(index v).val + (y (Fin.last d)).val)
    rw [ih,Nat.mul_add]
    omega

private theorem product_zero (d : Nat) (f : Fin d → Int) (i : Fin d) (h : f i = 0) :
    Tensor.product d f = 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [Tensor.product]
    cases i using Fin.lastCases with
    | last => rw [h,Int.mul_zero]
    | cast i => rw [ih _ i h,Int.zero_mul]

private theorem product_const (d : Nat) (c : Int) :
    Tensor.product d (fun _ => c) = c^d := by
  induction d with
  | zero => simp [Tensor.product]
  | succ d ih => rw [Tensor.product,ih,Int.pow_succ]

theorem digit_hit (x y : Word r d) :
    Tensor.product d (fun i => digit r (x i) (y i) (plus x y i)) =
      (scale (degree r))^d := by
  simp only [digit,plus,ite_true]
  exact product_const ..

theorem digit_miss (x y : Word r d) (z : Word (size r) d) (ne : z ≠ plus x y) :
    Tensor.product d (fun i => digit r (x i) (y i) (z i)) = 0 := by
  have h : ∃ i, (x i).val + (y i).val ≠ (z i).val := by
    apply Classical.byContradiction
    intro hn
    apply ne
    funext i
    exact Fin.ext (Eq.symm (Classical.byContradiction fun h => hn ⟨i,h⟩))
  obtain ⟨i,hi⟩ := h
  exact product_zero d _ i (ite_eq_right hi)

/-- Test the materialized digit output against arbitrary weights. -/
theorem execute_weighted (f g : Word r d → Int) (w : Word (size r) d → Int) :
    let out := ((factor r).execute d (columns r d f) (columns r d g)).1
    sum (size r) d (fun z => read (size r) d out z * w z) =
      (scale (degree r))^d *
        sum r d (fun x => sum r d (fun y => f x * g y * w (plus x y))) := by
  dsimp only
  simp only [Factor.execute_correct (factor_exact r),Factor.full,read_columns,← sum_right]
  rw [sum_swap (size r) d r d,←sum_left]
  apply congrArg (sum r d)
  funext x
  rw [sum_swap (size r) d r d,←sum_left]
  apply congrArg (sum r d)
  funext y
  rw [sum_single (plus x y)]
  · rw [digit_hit]
    ac_rfl
  · intro z ne
    rw [digit_miss x y z ne,Int.mul_zero,Int.zero_mul]

end MSSC.Cyclic
