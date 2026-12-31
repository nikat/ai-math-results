import MSSC.Families

/-!
Transposing the matrix of part and colour counts preserves the ratio
between the number of all words and the number compatible with a split.
-/
namespace MSSC.Covering

def vec (a b c : Nat) : List Tint :=
  List.replicate a 0 ++ List.replicate b 1 ++ List.replicate c 2

def column (t : Triple) (i : Tint) : List Tint :=
  vec (t.1.count i) (t.2.1.count i) (t.2.2.count i)

def dual (t : Triple) : Triple := (column t 0, column t 1, column t 2)

abbrev whole (t : Triple) := classCount (tripleShape t).flatten

abbrev pieces (t : Triple) := partCount (tripleShape t)

theorem column_length (t : Triple) (i : Tint) :
    (column t i).length = (tripleShape t).flatten.count i := by
  simp [column, vec, tripleShape]

theorem column_zero (t : Triple) (i : Tint) : (column t i).count 0 = t.1.count i := by
  simp [column, vec, List.count_replicate]

theorem column_one (t : Triple) (i : Tint) : (column t i).count 1 = t.2.1.count i := by
  simp [column, vec, List.count_replicate]

theorem column_two (t : Triple) (i : Tint) : (column t i).count 2 = t.2.2.count i := by
  simp [column, vec, List.count_replicate]

theorem dual_length (t : Triple) :
    (tripleShape (dual t)).flatten.length = (tripleShape t).flatten.length := by
  change ([column t 0, column t 1, column t 2] : Shape).flatten.length = _
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil,
    List.length_append, column_length, ← Nat.add_assoc]
  exact count_total _

/-- Product of all nine cell factorials. -/
private def cells (t : Triple) : Nat := mult t.1 * mult t.2.1 * mult t.2.2

private theorem cells_dual (t : Triple) : cells (dual t) = cells t := by
  simp only [cells, dual, mult, column_zero, column_one, column_two]
  ac_rfl

private theorem pieces_mul (t : Triple) :
    pieces t * cells t = fact t.1.length * fact t.2.1.length * fact t.2.2.length := by
  simp only [pieces, tripleShape, partCount, Nat.mul_one, cells, ← classCount_mul]
  ac_rfl

private theorem row_totals (t : Triple) :
    pieces t * cells t = mult (tripleShape (dual t)).flatten := by
  rw [pieces_mul]
  simp only [mult, tripleShape, dual, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.count_append, column_zero, column_one, column_two, ← Nat.add_assoc, count_total]

private theorem column_totals (t : Triple) :
    pieces (dual t) * cells t = mult (tripleShape t).flatten := by
  rw [← cells_dual, pieces_mul]
  simp only [dual, column_length, mult]

/-- Multiply both sides by the cell factorials. Each side then counts
all permutations of the labelled positions. -/
theorem ratio_dual (t : Triple) : whole t * pieces (dual t) = whole (dual t) * pieces t := by
  have pos : 0 < cells t := Nat.mul_pos (Nat.mul_pos (mult_pos _) (mult_pos _)) (mult_pos _)
  apply Nat.eq_of_mul_eq_mul_right pos
  rw [Nat.mul_assoc, column_totals, Nat.mul_assoc, row_totals,
    whole, whole, classCount_mul, classCount_mul, dual_length]

end MSSC.Covering
