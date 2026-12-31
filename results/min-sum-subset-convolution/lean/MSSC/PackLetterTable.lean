import MSSC.PackField

/-! A static finite letter kernel, parameterized by its row, column
and inner widths. The inequalities refer to the actual list sizes. -/
namespace MSSC.Edition2.Binary.Zone
open Mask RAM.Flow RAM.Flow.LetterK RAM.Flow.MosaicK Covering Covering.Quota

variable (z : Zone) (r : Nat) (Z X : List Tint)

theorem table {b o u p g : Nat}
    (tail : X.count 2 = 0) (len : Z.length+X.length ≤ g)
    (pos : 0 < b) (opos : 0 < o) (upos : 0 < u)
    (room : (b*o+o*u+u*b)^2 < 4*b*o*u*p)
    (slack : r+p < g) (col : b+o ≤ p) (inner : u+b ≤ p)
    (rows : ways (Z.length+X.length) (Z.count 0+X.count 0) ≤ 2^u)
    (cols : (splitCover [Z,X]).length * (ways Z.length (Z.count 1) *
        2^(Z.length-Z.count 1)) ≤ 2^(r+o))
    (w digit : Nat) (positive : 0 < digit) :
    let L := z.spec r Z X b
    ∃ K, ∃ E : ScaledEngine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length)
      (Z.length+X.length) (splitCover [Z,X]).length K (2^g) w digit,
      E.T = L.T ∧ E.δ = L.h-L.q := by
  let L := z.spec r Z X b
  have rx : L.need + L.q ≤ L.h := by
    change Z.count 0 + Z.count 1 ≤ Z.length
    have := count_total Z
    omega
  have yf : X.count 1 ≤ Z.length+X.length-L.h := by
    change X.count 1 ≤ Z.length+X.length-Z.length
    have := count_total X
    omega
  have xf : L.x = L.need+(Z.length+X.length-L.h-X.count 1) := by
    change Z.count 0+X.count 0 = Z.count 0+(Z.length+X.length-Z.length-X.count 1)
    have := count_total X
    omega
  have hx : L.R*2^L.t*ways (Z.length+X.length) L.x ≤ 2^g := by
    apply Nat.le_trans (Nat.mul_le_mul_left (2^b*2^r) rows)
    rw [←Nat.pow_add,←Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hy : ways (Z.length+X.length) L.y ≤ 2^g :=
    Nat.le_trans (ways_le ..) (Nat.pow_le_pow_right (by decide) len)
  have hz : L.R*((splitCover [Z,X]).length * (ways L.h L.q * 2^(L.h-L.q))) ≤ 2^g := by
    apply Nat.le_trans (Nat.mul_le_mul_left (2^b) cols)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have dim := L.dimensions
  have a := Nat.eq_of_mul_eq_mul_left L.rows dim.2.2
  have d := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos L.rows (Nat.two_pow_pos _)) dim.1
  apply L.walsh_engine (z.linear r Z X) rx (X.count 1) yf xf rfl w digit positive hx hy hz
    pos opos upos (k:=1) (by decide) room
  · rw [Nat.pow_one]; exact Nat.le_refl _
  · rw [Nat.pow_one,Nat.pow_one,a,← Nat.pow_add]
    exact cols
  · rw [Nat.pow_one,d]
    exact rows
  · rw [Nat.pow_one,Nat.pow_one,← Nat.pow_add]
    exact Nat.pow_lt_pow_right (by decide) slack

end MSSC.Edition2.Binary.Zone
