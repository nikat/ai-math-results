import MSSC.PackSheetEmit

/-! The tensor test for one letter in the coordinates of the
chosen split. The suffix sets are complementary there. -/
namespace MSSC.Edition2.Block.Sheet
open Mask Covering RAM.Flow RAM.Flow.LetterK Masks MSSC.Edition2.Suffix

variable {m d r : Nat} (p : Sheet m d r) (i : Fin r)

def pre (x : Index (m+d)) := head (p.order i) x
def suf (x : Index (m+d)) := tail (p.order i) x

theorem count (x : Index (m+d)) :
    OrbitK.wt (fun k => p.L.field i k && bitsOf x k) = ones m (p.pre i x) := by
  simp only [p.field]
  exact head_count ..

theorem equal_front (x : Index (m+d)) {v : Nat} (hv : v < 2^m) :
    (∀ k, p.L.field i k = true → bitsOf x k = bitsOf (p.placed i v) k) ↔
    p.pre i x = v := by
  constructor
  · intro h
    apply ext (head_lt ..) hv
    intro j hj
    let k : Fin (m+d) := ⟨(p.order i).get j,(p.order i).bound (by omega)⟩
    have s : (p.order i).pos k.val = j := (p.order i).pos_get (by omega)
    have t : (p.order i).pos k.val < m := by rwa [s]
    have f : p.L.field i k = true := by rw [p.field,decide_eq_true t]
    have e := h k f
    rw [← head_bit _ _ _ t,p.placed_bit,s] at e
    rw [← bit_cell,← bit_cell,e]
  · intro h k hk
    rw [p.field,decide_eq_true_eq] at hk
    rw [← head_bit _ _ _ hk,p.placed_bit,← h]
    rfl

theorem comp_bits (u v : Nat) (j : Nat) :
    ((bit u j && bit v j) = false ∧ (bit u j || bit v j) = true) ↔ cell u j + cell v j = 1 := by
  rw [← bit_cell,← bit_cell]
  cases bit u j <;> cases bit v j <;> decide

theorem sides (x y : Index (m+d)) :
    (∀ k, p.L.field i k = false →
      (bitsOf x k && bitsOf y k) = false ∧ (bitsOf x k || bitsOf y k) = true) ↔
    p.suf i y = Suffix.flip d (p.suf i x) := by
  constructor
  · intro h
    apply ext (tail_lt ..) (flip_lt (tail_lt ..))
    intro j hj
    let k : Fin (m+d) := ⟨(p.order i).get (m+j),(p.order i).bound (by omega)⟩
    have s : (p.order i).pos k.val = m+j := (p.order i).pos_get (by omega)
    have t : m ≤ (p.order i).pos k.val := by rw [s];omega
    have f : p.L.field i k = false := by rw [p.field,decide_eq_false_iff_not];omega
    have e := h k f
    rw [← tail_bit _ _ _ t,← tail_bit _ _ _ t,s,Nat.add_sub_cancel_left,comp_bits] at e
    have a := flip_bit (tail (p.order i) x) hj
    omega
  · intro h k hk
    rw [p.field,decide_eq_false_iff_not] at hk
    have le := Nat.le_of_not_gt hk
    have t := (p.order i).inside k.isLt
    rw [← tail_bit _ _ _ le,← tail_bit _ _ _ le,comp_bits]
    unfold suf at h
    rw [h,Nat.add_comm]
    exact flip_bit _ (by omega)

end MSSC.Edition2.Block.Sheet
