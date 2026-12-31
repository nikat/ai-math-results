import MSSC.PackCellCharge

/-! Enumerate the true output cells of a letter. The pivot indices
used internally by the bank may have any weight. Actual output cells
have the prescribed weight before the canonical address shift. -/
namespace MSSC.Edition2.Block.Sheet
open Mask Kron Masks Covering.Quota Combinations
open MSSC.Edition2.Suffix

variable {m d r : Nat} (p : Sheet m d r)

abbrev cells := r * Cell.count m p.L.need p.L.q
abbrev cuts := ways d (p.L.x-p.L.need)

def split (z : Fin p.cells) : Fin r := leftFin z
def cell (z : Fin p.cells) : Cell m p.L.need p.L.q := Cell.get (rightFin z)
def encode (i : Fin r) (u : Cell m p.L.need p.L.q) : Fin p.cells := pairFin i u.index

theorem encode_cell (z : Fin p.cells) : p.encode (p.split z) (p.cell z) = z := by
  rw [encode,cell,split,Cell.index_get,pairFin_eta]

theorem split_encode (i : Fin r) (u : Cell m p.L.need p.L.q) : p.split (p.encode i u) = i :=
  leftFin_pairFin ..

theorem cell_encode (i : Fin r) (u : Cell m p.L.need p.L.q) : p.cell (p.encode i u) = u := by
  rw [cell,encode,rightFin_pairFin,u.get_index]

def z (g : Addr p.L.t) (row : Fin p.L.R) (c : Fin p.cells) : Fin p.C :=
  p.emit (p.split c) g (p.cell c).I (p.cell c).J row

def E (a : Addr p.L.t) (c : Fin p.cells) :=
  p.donor a (p.cell c).I (p.cell c).J

def U (b : Fin p.cuts) := unrank d (p.L.x-p.L.need) b.val

def X (a : Addr p.L.t) (c : Fin p.cells) (b : Fin p.cuts) :=
  p.cutX (p.split c) a (p.cell c).I (p.cell c).J (p.U b)

def Y (c : Fin p.cells) (b : Fin p.cuts) :=
  p.cutY (p.split c) (p.cell c).J (p.U b)

def cut (c : Fin p.cells) (j : Fin p.L.xs.length) :=
  rank d (p.L.x-p.L.need) (p.suf (p.split c) (p.wholeX j))

structure Format : Prop where
  front : p.L.need ≤ p.L.x
  left : p.L.x-p.L.need ≤ d
  right : p.L.y = p.L.q+(d-(p.L.x-p.L.need))

variable {p}

theorem cuts_pos (f : p.Format) : 0 < p.cuts := (ways_pos ..).mpr f.left

theorem cut_id (f : p.Format) {a : Addr p.L.t} {c : Fin p.cells}
    (wt : ones m (p.E a c) = p.L.need) (b : Fin p.cuts) :
    p.cut c (p.X a c b) = b.val := by
  have h := p.realizes (p.split c) a (p.cell c).wI (p.cell c).wJ (p.cell c).aJ
    (Nat.add_sub_of_le f.front).symm f.right wt (unrank_lt b.isLt) (unrank_ones b.isLt)
    (⟨0,p.L.rows⟩)
  rw [cut,X,U,h.2,rank_unrank b.isLt]

theorem coefficient (f : p.Format) (g a : Addr p.L.t) (row row' : Fin p.L.R)
    (j : Fin p.L.xs.length) (k : Fin p.L.ys.length) (c : Fin p.cells) :
    p.L.T.Fits (p.x row (translate g a) j) (p.y k) (p.z g row' c) ↔
      row = row' ∧ ones m (p.E a c) = p.L.need ∧
        ∃ b : Fin p.cuts, p.X a c b = j ∧ p.Y c b = k := by
  rw [z,p.unique (p.split c) a (p.cell c).wI (p.cell c).wJ (p.cell c).aJ
    (Nat.add_sub_of_le f.front).symm f.right (p.cell c).empty]
  constructor
  · rintro ⟨h,w,b,hb,q,x,y⟩
    refine ⟨h,w,⟨_,rank_lt hb q⟩,?_,?_⟩ <;>
      simp only [X,Y,U,unrank_rank hb q] <;> assumption
  · rintro ⟨h,w,b,x,y⟩
    exact ⟨h,w,_,unrank_lt b.isLt,unrank_ones b.isLt,x,y⟩

end MSSC.Edition2.Block.Sheet
