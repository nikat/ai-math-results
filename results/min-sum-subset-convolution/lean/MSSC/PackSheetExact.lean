import MSSC.PackSheetMatch

/-! One actual coefficient of the generated integer tensor. A
translation on addresses cancels the shifted test pivot, preserving
all multiplicities and all split labels. -/
namespace MSSC.Edition2.Block.Sheet
open Mask Covering RAM.Flow RAM.Flow.LetterK Masks MSSC.Edition2.Suffix

variable {m d r : Nat} (p : Sheet m d r) (i : Fin r)
  (g a : Addr p.L.t) (u v : Nat)

theorem cancel (k : Fin (m+d)) (hk : p.L.field i k = true) :
    shiftBit (bitsOf (p.placed i (p.donor g u v)) k) (bitsOf (p.placed i v) k)
      (p.L.action (translate g a) i k) =
    bitsOf (p.placed i (p.donor a u v)) k := by
  rw [p.shifted _ _ _ _ k hk,p.shifted _ a _ _ k hk]
  exact congrFun (shift_cancel _ (p.lin i) (bitsOf (p.placed i u))
    (bitsOf (p.placed i v)) g a) k

def Valid (row row' : Fin p.L.R) (j : Fin p.L.xs.length) (k : Fin p.L.ys.length) :=
  row = row' ∧ ones m (p.donor a u v) = p.L.need ∧
  p.pre i (p.wholeY k) = v ∧ p.pre i (p.wholeX j) = p.donor a u v ∧
  p.suf i (p.wholeY k) = Suffix.flip d (p.suf i (p.wholeX j))

theorem exact (hu : u < 2^m) (hv : v < 2^m) (h : Apart m u v) (q : ones m v = p.L.q)
    (row row' : Fin p.L.R) (j : Fin p.L.xs.length) (k : Fin p.L.ys.length) :
    p.L.T.Fits (p.x row (translate g a) j) (p.y k) (p.emit i g u v row') ↔
      p.Valid i a u v row row' j k := by
  simp only [DonorK.LocalTensor.Fits,p.x_spec,p.y_spec,p.emit_ok i g u v hu hv h q]
  have eq (k : Fin (m+d)) (hk : p.L.field i k = true) := p.cancel i g a u v k hk
  have c := p.count i (p.wholeX j)
  unfold OrbitK.wt at c
  have pe := p.equal_front i (p.wholeX j) (p.donor_bound a u v hu hv)
  rw [c,p.equal_front i (p.wholeY k) hv,p.sides]
  constructor
  · rintro ⟨r,w,b,m,f⟩
    have e := pe.mp fun k hk => (m k hk).trans (eq k hk)
    rw [e] at w
    exact ⟨Fin.ext r,w,b,e,f⟩
  · rintro ⟨r,w,b,m,f⟩
    rw [← m] at w
    exact ⟨congrArg Fin.val r,w,b,fun k hk => (pe.mpr m k hk).trans (eq k hk).symm,f⟩

end MSSC.Edition2.Block.Sheet
