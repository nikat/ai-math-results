import MSSC.PackSheetCut

/-! Exact support of a block coefficient over whole masks. The free
row, actual address and chosen suffix cut determine the two inputs. -/
namespace MSSC.Edition2.Block.Sheet
open Mask Masks MSSC.Edition2.Suffix

variable {m d r : Nat} (p : Sheet m d r) (i : Fin r) (a : Addr p.L.t)
    {u v b l : Nat}

theorem cutX_spec (hu : u < 2^m) (hv : v < 2^m) (one : p.L.x = p.L.need+l)
    (wt : ones m (p.donor a u v) = p.L.need) (num : ones d b = l) :
    p.wholeX (p.cutX i a u v b) = put (p.order i) (p.donor a u v) b := by
  apply p.first_get
  rw [put_count _ (p.donor_bound a u v hu hv),wt,num,one]

theorem cutY_spec (hv : v < 2^m) (q : ones m v = p.L.q) (two : p.L.y = p.L.q+(d-l))
    (num : ones d b = l) :
    p.wholeY (p.cutY i v b) = put (p.order i) v (Suffix.flip d b) := by
  apply p.second_get
  have h := flip_ones b d
  rw [put_count _ hv,q,two]
  omega

theorem realizes (hu : u < 2^m) (hv : v < 2^m) (q : ones m v = p.L.q)
    (one : p.L.x = p.L.need+l) (two : p.L.y = p.L.q+(d-l))
    (wt : ones m (p.donor a u v) = p.L.need)
    (hb : b < 2^d) (num : ones d b = l) (row : Fin p.L.R) :
    p.Valid i a u v row row (p.cutX i a u v b) (p.cutY i v b) ∧
      p.suf i (p.wholeX (p.cutX i a u v b)) = b := by
  have h := p.donor_bound a u v hu hv
  rw [Valid,p.cutX_spec i a hu hv one wt num,p.cutY_spec i hv q two num,
    pre,pre,suf,suf,head_put _ hv (flip_lt hb),head_put _ h hb,
    tail_put _ h hb,tail_put _ hv (flip_lt hb)]
  exact ⟨⟨rfl,wt,rfl,rfl,rfl⟩,rfl⟩

theorem unique (hu : u < 2^m) (hv : v < 2^m) (q : ones m v = p.L.q)
    (one : p.L.x = p.L.need+l) (two : p.L.y = p.L.q+(d-l))
    (h : Apart m u v) (g : Addr p.L.t) (row row' : Fin p.L.R)
    (j : Fin p.L.xs.length) (k : Fin p.L.ys.length) :
    p.L.T.Fits (p.x row (translate g a) j) (p.y k) (p.emit i g u v row') ↔
      row = row' ∧ ones m (p.donor a u v) = p.L.need ∧
      ∃ b < 2^d, ones d b = l ∧ p.cutX i a u v b = j ∧ p.cutY i v b = k := by
  rw [p.exact i g a u v hu hv h q]
  constructor
  · intro f
    obtain ⟨hb,n,c,e⟩ := p.recover i a u v f
    exact ⟨f.1,f.2.1,_,hb,by omega,c,e⟩
  · rintro ⟨rfl,w,b,t,n,rfl,rfl⟩
    exact (p.realizes i a hu hv q one two w t n row).1

end MSSC.Edition2.Block.Sheet
