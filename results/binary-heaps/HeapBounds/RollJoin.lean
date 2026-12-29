import HeapBounds.RollSheet

/-! Gather the unary terms with a constant column and the remaining
products with the two indicated columns. The reverse order needs only
a transposed read. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option Elab.async false


namespace Wide
abbrev Matrix := Slot → Slot → ℤ

def combine (z : Field) (w : ℕ) (a : Matrix) : ℤ :=
  match z with
  | .fee => 1922*a (some .price) none + 930*(a none (some .vacancy) -
      w*Small.denom*Small.cost (Small.index base) 0 .vacancy)
  | .reg => 62*(w*Small.denom*Small.denom + 30*a (some .normal) none)
  | .h0 => 1922*(a (some .g0) none + a none (some .zero))
  | .h1 => 1922*(a (some .g1) none + a none (some .zero)) + 930*a (some .normal) (some .inc1)
  | .h2 => 1922*(a (some .g2) none + a none (some .zero)) + 930*a (some .normal) (some .inc2)
  | .a1 => 930*(a (some .oa1) none + a none (some .adj1) - a (some .normal) (some .adj1)) -
      225*(a (some .on) (some .inc1) + a (some .oi1) (some .normal))
  | .a2 => 930*(a (some .oa2) none + a none (some .adj2) - a (some .normal) (some .adj2)) -
      225*(a (some .on) (some .inc2) + a (some .oi2) (some .normal))

theorem combine_eq (z : Field) (i j : ℕ) (s : Slips) :
    combine z (width s) (fun p q => product p q i j s) =
      total Small.denom Small.cost z i j s := by
  induction s with
  | nil => cases z <;> simp [combine,width,total,product]
  | cons t s ih =>
    rcases t with ⟨x,y,n⟩
    rw [total,← ih]
    cases z <;> simp only [combine,width,Nat.cast_add,product,cell,code] <;> ring

theorem transpose (p q : Slot) (i j : ℕ) (s : Slips) :
    product p q i j (backward s) = product q p j i s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨x,y,n⟩
    simp only [backward,List.map_cons,product] at *
    rw [ih,mul_comm (code Small.denom (Small.cost y i) p)]

theorem same_width (s : Slips) : width (backward s) = width s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    rcases a with ⟨x,y,n⟩
    simp only [backward,List.map_cons,width] at *
    rw [ih]

def entry (s : Slips) (z : Field) (b : Bool) (i j : ℕ) : ℤ :=
  combine z (width s) (fun p q =>
    if b then extract (weighted q p s) j i else extract (weighted p q s) i j)

theorem entry_eq (s : Slips) (z : Field) (b : Bool) {i j : ℕ}
    (hi : i ≤ 8) (hj : j ≤ 8) (hw : width s ≤ maximum) :
    entry s z b i j = total Small.denom Small.cost z i j (order s b) := by
  rw [entry,← combine_eq]
  cases b
  · simp only [order,Bool.false_eq_true,ite_false,exact_product _ _ hi hj hw]
  · simp only [order,ite_true,same_width,transpose,exact_product _ _ hj hi hw]

end Wide

end
end HeapBounds.Truncation.Concrete.Count.Roll

