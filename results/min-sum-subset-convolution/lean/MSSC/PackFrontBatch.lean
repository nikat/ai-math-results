import MSSC.PackAccessVector

/-! For a fixed second mask, enumerate the entire image in each
row and keep precisely the first masks with the prescribed quota. -/
namespace MSSC.Edition2.Dense.Parcel
open Block Masks MSSC.Edition2.Suffix

variable {m d r : Nat} {p : Sheet m d r} (w : Parcel p)

def columns := 2^w.q.degree
def candidates := w.live*w.columns
def col (i : Nat) := i % w.columns
def line (i : Nat) := i / w.columns
def code (i : Nat) := w.q.value (w.global (w.line i)) (w.col i)
def good (i : Nat) := ones w.q.width (w.code i) == w.v.z.i
def kept := (List.range w.candidates).filter w.good

theorem columns_pos : 0 < w.columns := Nat.two_pow_pos _
theorem col_lt (i : Nat) : w.col i < 2^w.q.degree := Nat.mod_lt _ w.columns_pos
theorem line_lt {i : Nat} (h : i < w.candidates) : w.line i < w.live :=
  (Nat.div_lt_iff_lt_mul w.columns_pos).mpr h

theorem candidate_bound : w.candidates ≤ 2^w.q.width := by
  have h : w.live ≤ 2^w.q.height :=
    Nat.pow_le_pow_right (by decide) (Nat.min_le_left ..)
  rw [← w.q.dimension,Nat.pow_add]
  exact Nat.mul_le_mul_right _ h

theorem code_lt {i : Nat} (h : i < w.candidates) : w.code i < 2^w.q.width :=
  w.q.value_lt (w.row_range (w.line_lt h)) (w.col_lt _)

theorem row_code (i : Nat) : w.q.row (w.code i) = w.global (w.line i) :=
  w.q.row_value _ (w.col_lt _)

theorem key_code (i : Nat) : w.q.key (w.code i) = w.col i :=
  w.q.key_value _ (w.col_lt _)

theorem slot (i : Fin w.kept.length) :
    w.kept.get i < w.candidates ∧ ones w.q.width (w.code (w.kept.get i)) = w.v.z.i := by
  have h := List.mem_filter.mp (show w.kept.get i ∈
    (List.range w.candidates).filter w.good from List.get_mem ..)
  exact ⟨List.mem_range.mp h.1,beq_iff_eq.mp h.2⟩

abbrev Position := Fin w.kept.length

def localLine (i : w.Position) : Fin w.live := ⟨_,w.line_lt (w.slot i).1⟩

def cell (i : w.Position) : w.v.Front :=
  let x := w.code (w.kept.get i)
  ⟨scatter w.v.z.n (Suffix.flip w.v.z.n w.j) x,w.j,scatter_lt ..,w.size,
    (scatter_count ..).trans (w.slot i).2,w.quota,apart_flip.mpr (scatter_sub _ _ _)⟩

theorem cell_eq (i : w.Position) : (w.cell i).J = w.j := rfl

theorem cell_code (i : w.Position) : (w.cell i).code = w.code (w.kept.get i) :=
  gather_scatter _ _ _ (w.code_lt (w.slot i).1)

theorem cell_row (i : w.Position) :
    w.global (w.localLine i).val = w.q.row (w.cell i).code := by
  rw [w.cell_code,w.row_code]
  rfl

theorem code_inj {i j : Nat} (hi : i < w.candidates) (hj : j < w.candidates)
    (h : w.code i = w.code j) : i=j := by
  have a : w.col i = w.col j := by rw [← w.key_code,h,w.key_code]
  have b : w.global (w.line i) = w.global (w.line j) := by rw [← w.row_code,h,w.row_code]
  have e : w.line i = w.line j := by
    rw [← w.q.local_id w.u w.start (w.line_lt hi)]
    exact (congrArg (w.q.localRow w.u) b).trans (w.q.local_id w.u w.start (w.line_lt hj))
  calc
    i = w.col i + w.columns*w.line i := (Nat.mod_add_div ..).symm
    _ = w.col j + w.columns*w.line j := by rw [a,e]
    _ = j := Nat.mod_add_div ..

theorem cell_inj {i j : w.Position} (h : w.cell i = w.cell j) : i=j := by
  have t : w.kept.get i = w.kept.get j :=
    w.code_inj (w.slot i).1 (w.slot j).1 (by rw [← w.cell_code,h,w.cell_code])
  have nd : w.kept.Nodup := List.nodup_range.filter _
  exact Fin.ext ((nd.getElem_inj (hi:=i.isLt) (hj:=j.isLt)).mp t)

end MSSC.Edition2.Dense.Parcel
