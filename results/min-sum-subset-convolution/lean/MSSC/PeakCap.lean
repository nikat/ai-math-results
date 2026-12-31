import MSSC.DualProduct
import MSSC.GlobalCover

/-!
An integer bound for the cost of covering a list of chunks. Transpose
each chunk's contingency table to count allocations of parts within a
colour. Concatenation bounds the numerator of the resulting ratio.
-/
namespace MSSC.Covering

theorem split_ratio (B : Shape) {n : Nat} (h : B.flatten.length ≤ n) :
    (splitCover B).length * partCount B ≤ (4*n+2) * classCount B.flatten := by
  let I := classCount B.flatten
  let P := partCount B
  have cap : P ≤ I := partCount_le B
  have a : ((I+P-1)/P)*P ≤ 2*I := Nat.le_trans (Nat.div_mul_le_self _ _) (by omega)
  have b : I.log2 + 1 ≤ 2*n+1 := by
    have : I.log2 ≤ 2*B.flatten.length := classCount_log _
    omega
  apply Nat.le_trans (Nat.mul_le_mul_right _ (splitCover_spec B).2.2)
  change ((I+P-1)/P * (I.log2+1))*P ≤ (4*n+2)*I
  calc
    _ = ((I+P-1)/P*P)*(I.log2+1) := by ac_rfl
    _ ≤ 2*I*(2*n+1) := Nat.mul_le_mul a b
    _ = (4*n+2)*I := by rw [show 4*n+2 = 2*(2*n+1) by omega]; ac_rfl

theorem dual_split_ratio (t : Triple) {n : Nat} (h : (tripleShape t).flatten.length ≤ n) :
    (splitCover (tripleShape t)).length * pieces (dual t) ≤ (4*n+2) * whole (dual t) := by
  apply Nat.le_of_mul_le_mul_right _ (partCount_pos (tripleShape t))
  rw [Nat.mul_assoc (4*n+2),←ratio_dual,←Nat.mul_assoc (4*n+2),Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ (split_ratio _ h)

theorem chunk_dual_ratio (ts : List Triple) {n : Nat}
    (h : (ts.map (fun t => (tripleShape t).flatten)).flatten.length ≤ n) :
    (chunkOrders ts).length * (ts.map (fun s => pieces (dual s))).prod ≤
      (4*n+2)^ts.length * (ts.map (fun s => whole (dual s))).prod := by
  induction ts with
  | nil => simp [chunkOrders]
  | cons t ts ih =>
    rw [List.map_cons,List.flatten_cons,List.length_append] at h
    rw [chunkOrders,map_product_length,List.map_cons,List.prod_cons,List.map_cons,
      List.prod_cons,List.length_cons,Nat.pow_succ]
    have hh := Nat.mul_le_mul (dual_split_ratio t (n:=n) (by omega)) (ih (by omega))
    exact Nat.le_trans (Nat.le_of_eq (by ac_rfl)) (Nat.le_trans hh (Nat.le_of_eq (by ac_rfl)))

theorem FitsChunks.length_eq {ts : List Triple} {qs : Shape} (h : FitsChunks ts qs) :
    ts.length = qs.length := by
  induction ts generalizing qs with
  | nil => cases qs <;> first | rfl | contradiction
  | cons t ts ih =>
    cases qs with
    | nil => contradiction
    | cons q qs =>
      rw [FitsChunks] at h
      exact congrArg Nat.succ (ih h.2)

theorem ratio_back {x y : Nat} {t : Triple}
    (h : x * pieces (dual t) ≤ y * whole (dual t)) :
    x * pieces t ≤ y * whole t := by
  apply Nat.le_of_mul_le_mul_right _ (partCount_pos (tripleShape (dual t)))
  rw [Nat.mul_assoc y,ratio_dual,← Nat.mul_assoc y,Nat.mul_right_comm]
  exact Nat.mul_le_mul_right _ h

end MSSC.Covering
