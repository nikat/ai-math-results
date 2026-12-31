import MSSC.PackTargetPair

/-! Nonzero terms in one bank answer all come from actual cuts.
The inverse retains the full address even for a stationary mask. -/
namespace MSSC.Edition2.Dense
open Block Masks Kron Combinations Covering.Quota MSSC.Edition2.Suffix

variable {m d r : Nat} {p : Sheet m d r} {w : Parcel p}

theorem split_ext {a b : Nat} {u v : Fin (a*b)}
    (h : leftFin u = leftFin v) (k : rightFin u = rightFin v) : u=v := by
  exact (pairFin_eta u).symm.trans ((pairFin_inj.mpr ⟨h,k⟩).trans (pairFin_eta v))

theorem digits_ext {a b : Nat} {x y : Fin (a^b)}
    (e : Little.digits x = Little.digits y) : x=y := by
  rw [← Little.code_digits x,← Little.code_digits y,e]

theorem unrank_ext {a b : Nat} {x y : Fin (ways a b)}
    (e : unrank a b x.val = unrank a b y.val) : x=y := by
  apply Fin.ext
  rw [← rank_unrank x.isLt,e,rank_unrank y.isLt]

theorem Parcel.left_ext {x y : w.Left} (h : w.l x = w.l y) (k : w.a x = w.a y)
    (e : w.x x = w.x y) (f : w.U x = w.U y) : x=y :=
  split_ext (split_ext (split_ext h (Fin.ext k)) (digits_ext e)) (unrank_ext f)

theorem Parcel.right_ext {x y : w.Right} (e : w.y x = w.y y) (f : w.V x = w.V y) : x=y :=
  split_ext (digits_ext e) (unrank_ext f)

namespace Target

variable (z : Target w)

theorem preimage (format : p.Format) (x : w.Left) (y : w.Right)
    (size : ones w.v.z.n (w.E x) = w.v.z.i)
    (suf : Union w.v.D (w.U x) (w.V y) z.s) (ok : z.product x y = 1) :
    ∃ b : Occ w, z.Valid b ∧ z.pair b = (x,y) := by
  rw [z.product_eq,Sheet.term_one format,w.row_eq] at ok
  obtain ⟨row,valid,u,first,second⟩ := ok
  obtain ⟨j,hj,kj⟩ := z.inverse (w.U_valid x).1 (w.V_valid y).1 suf (w.U_valid x).2
  have lt : w.a x < 2^w.v.t := (rightFin (leftFin (leftFin x))).isLt
  let b : Occ w := (⟨z.γ ^^^ w.a x,Nat.xor_lt_two_pow z.γ_lt lt⟩,j,Little.code u)
  have aa : z.γ ^^^ b.1.val = w.a x := by
    simp only [b,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  have X : z.partX b = w.x x := by
    simp only [partX,b,Little.digits_code]
    exact first
  have Y : z.partY b = w.y y := by
    simp only [partY,b,Little.digits_code]
    exact second
  obtain ⟨a,c,d,e⟩ := z.unpackX b
  obtain ⟨f,g⟩ := z.unpackY b
  have ix : z.inputX b = x := Parcel.left_ext (w:=w)
    (a.trans row.symm) (c.trans aa) (d.trans X) (e.trans hj)
  have iy : z.inputY b = y := Parcel.right_ext (w:=w) (f.trans Y) (g.trans kj)
  refine ⟨b,⟨?_,valid⟩,Prod.ext ix iy⟩
  rw [← (z.direct b).1,ix,size]

end Target
end MSSC.Edition2.Dense
