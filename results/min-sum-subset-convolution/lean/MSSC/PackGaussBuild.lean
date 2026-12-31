import MSSC.PackGaussTraversal

/-! Construct the pivot history from the actual input matrix.
The accumulator has at most 2wt bits, with w and t polynomial. -/
namespace MSSC.Edition2.Gauss
variable {I : Type} {S : Scope I} {w a t e : I → Nat}

theorem read_size (width : Reads S w) (bits : Reads S a) (count : Reads S t)
    (W : Poly S.n w) (T : Poly S.n t) :
    Reads S (fun x => size (w x) (a x) (t x)) := by
  have idx := count.sub (.const _ 1)
  have P := T.le fun x => Nat.sub_le (t x) 1
  have r := read_row width bits idx W P
  have c := read_col width bits idx W P
  have cap := W.le (fun x => show row _ (a x) (t x-1) ≤ w x from Nat.min_le_left ..)
  have next := c.ite_lt ((Reads.const _ 2).power r cap) r (r.add (.const _ 1))
  exact count.ite_eq (.const _ 0) (.const _ 0) next

theorem read_put {x : I → Nat} (width : Reads S w) (bits : Reads S a) (count : Reads S t)
    (W : Poly S.n w) (T : Poly S.n t) (value : Reads S x) :
    Reads S (fun j => put (w j) (a j) (t j) (x j)) :=
  bits.add (((Reads.const _ 2).power (width.mul count) (W.mul T)).mul value)

theorem read_book (width : Reads S w) (bits : Reads S e) (count : Reads S t)
    (W : Poly S.n w) (T : Poly S.n t) :
    Reads S (fun x => book (w x) (e x) (t x)) := by
  have large (x : I) (j : Nat) (h : j < t x) :
      book (w x) (e x) j < 2^(w x*(2*t x)) :=
    Nat.lt_of_lt_of_le (book_lt ..) (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_of_lt h))))
  apply scanNat (d:=fun x => book (w x) (e x)) count T (W.mul ((Poly.const _ 2).mul T))
    large (.const _ 0)
  intro J D p i ctx idx P _ acc
  have w' := width.view ctx
  have W' := W.view ctx
  have r := read_size w' acc idx W' P
  have current := read_part w' (bits.view ctx) idx W' P
  have next := read_apply w' acc idx W' P current (fun _ => part_lt ..)
  have first := (Reads.const _ 2).mul idx
  have cap := (Poly.const D.n 2).mul P
  have stored := read_put w' acc first W' cap r
  exact read_put w' stored (first.add (.const _ 1)) W' (cap.add (.const _ 1)) next

end MSSC.Edition2.Gauss
