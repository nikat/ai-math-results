import MSSC.PackSheetExact

/-! Recover a unique suffix cut from every compatible pair of whole
letters, and construct the two whole-letter indices from that cut. -/
namespace MSSC.Edition2.Masks
open MSSC.Edition2.Suffix

theorem combine_count {m x : Nat} (hx : x < 2^m) (d y : Nat) :
    ones (m+d) (x+2^m*y) = ones m x + ones d y := by
  induction d with
  | zero =>
    rw [Nat.add_zero,show ones 0 y = 0 by rfl,Nat.add_zero]
    exact nsum_congr fun _ hi => low _ _ hi
  | succ d ih =>
    rw [← Nat.add_assoc,ones_succ,ih,ones_succ y,Nat.add_assoc]
    have e : cell (x+2^m*y) (m+d) = cell y d := by
      rw [cell,Nat.pow_add,← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
        Nat.div_eq_of_lt hx,Nat.zero_add]
      rfl
    rw [e]

theorem put_count {m d x : Nat} (p : Order (m+d)) (hx : x < 2^m) (y : Nat) :
    ones (m+d) (put p x y).val = ones m x + ones d y :=
  (p.push_count _).trans (combine_count hx d y)

theorem parts_count {m d : Nat} (p : Order (m+d)) (x : Index (m+d)) :
    ones m (head p x) + ones d (tail p x) = ones (m+d) x.val := by
  rw [← put_count p (head_lt p x),put_parts]

end MSSC.Edition2.Masks

namespace MSSC.Edition2.Block.Sheet
open Mask Covering RAM.Flow RAM.Flow.LetterK Masks MSSC.Edition2.Suffix

variable {m d r : Nat} (p : Sheet m d r)
def first (x : Index (m+d)) := lookup p.L.xs p.L.xs_pos x
def second (y : Index (m+d)) := lookup p.L.ys p.L.ys_pos y

theorem first_get (x : Index (m+d)) (h : ones (m+d) x.val = p.L.x) :
    p.wholeX (p.first x) = x := by
  apply lookup_get
  exact (mem_slice ..).mpr ⟨fun _ _ => rfl,(wt_num _).trans h⟩

theorem second_get (y : Index (m+d)) (h : ones (m+d) y.val = p.L.y) :
    p.wholeY (p.second y) = y := by
  apply lookup_get
  exact (mem_slice ..).mpr ⟨fun _ _ => rfl,(wt_num _).trans h⟩

theorem first_size (j : Fin p.L.xs.length) :
    ones (m+d) (p.wholeX j).val = p.L.x := by
  rw [← wt_num]
  exact ((mem_slice ..).mp (List.get_mem p.L.xs j)).2

theorem second_size (k : Fin p.L.ys.length) :
    ones (m+d) (p.wholeY k).val = p.L.y := by
  rw [← wt_num]
  exact ((mem_slice ..).mp (List.get_mem p.L.ys k)).2

theorem first_id (j : Fin p.L.xs.length) : p.first (p.wholeX j) = j := by
  have t := p.first_get _ (p.first_size j)
  apply Fin.ext
  exact (slice_nodup _ _).getElem_inj.mp t

theorem second_id (j : Fin p.L.ys.length) : p.second (p.wholeY j) = j := by
  have t := p.second_get _ (p.second_size j)
  apply Fin.ext
  exact (slice_nodup _ _).getElem_inj.mp t

variable (i : Fin r) (a : Addr p.L.t) (u v : Nat)

def cutX (b : Nat) := p.first (put (p.order i) (p.donor a u v) b)
def cutY (b : Nat) := p.second (put (p.order i) v (Suffix.flip d b))

theorem recover {row row' : Fin p.L.R} {j : Fin p.L.xs.length} {k : Fin p.L.ys.length}
    (h : p.Valid i a u v row row' j k) :
    let b := p.suf i (p.wholeX j)
    b < 2^d ∧ ones d b = p.L.x-p.L.need ∧ p.cutX i a u v b = j ∧ p.cutY i v b = k := by
  obtain ⟨_,wt,y,x,t⟩ := h
  have q : ones m (p.pre i (p.wholeX j)) + ones d (p.suf i (p.wholeX j)) = p.L.x :=
    (parts_count (p.order i) _).trans (p.first_size j)
  rw [x,wt] at q
  dsimp only
  refine ⟨tail_lt ..,by omega,?_,?_⟩
  · rw [cutX,← x,pre,suf,put_parts,p.first_id]
  · rw [cutY,← y,← t,pre,suf,put_parts,p.second_id]

end MSSC.Edition2.Block.Sheet
