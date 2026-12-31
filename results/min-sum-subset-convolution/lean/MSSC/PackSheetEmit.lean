import MSSC.PackSheet

/-! The emitted test coordinate is always present in the finite
tensor, even though its pivot need not have prescribed weight. -/
namespace MSSC.Edition2.Block.Sheet
open Mask Covering RAM.Flow RAM.Flow.LetterK Masks MSSC.Edition2.Suffix

variable {m d r : Nat} (p : Sheet m d r)
  (i : Fin r) (a : Addr p.L.t) (u v : Nat)

def placed : Index (m+d) := put (p.order i) u 0
def donor := u ^^^ Join.change m (p.shift a) v
def emit (row : Fin p.L.R) : Fin p.C :=
  p.L.emit row i (p.placed i v) (p.placed i (p.donor a u v))

theorem placed_bit (k : Fin (m+d)) :
    bitsOf (p.placed i u) k = bit u ((p.order i).pos k.val) := by
  apply bit_ext
  simp only [placed,put,Nat.mul_zero,Nat.add_zero]
  exact (p.order i).push_bit _ k.isLt

theorem placed_field (hu : u < 2^m) (k : Fin (m+d))
    (h : bitsOf (p.placed i u) k = true) : p.L.field i k = true := by
  rw [p.field,decide_eq_true_eq]
  rw [p.placed_bit,bit_one] at h
  exact Nat.lt_of_not_ge fun b => by rw [Masks.outside hu b] at h; contradiction

theorem placed_count (hu : u < 2^m) :
    OrbitK.wt (bitsOf (p.placed i u)) = ones m u := by
  simp only [wt_num,placed,put,Nat.mul_zero,Nat.add_zero,Order.push_count]
  have h := part_count (Nat.le_add_right m d) u
  rwa [Nat.mod_eq_of_lt hu] at h

theorem placed_apart (h : Apart m u v) (hu : u < 2^m) (k : Fin (m+d))
    (b : bitsOf (p.placed i u) k = true) : bitsOf (p.placed i v) k = false := by
  have t := p.placed_field i u hu k b
  rw [p.field,decide_eq_true_eq] at t
  rw [p.placed_bit,bit_one] at b
  rw [p.placed_bit,← Bool.not_eq_true,bit_one]
  have := h _ t;omega

theorem donor_bound (hu : u < 2^m) (hv : v < 2^m) : p.donor a u v < 2^m :=
  Nat.xor_lt_two_pow hu (Join.change_lt hv _)

theorem donor_apart (h : Apart m u v) : Apart m (p.donor a u v) v := by
  intro k hk
  have e := h k hk
  rw [donor,xor_bit,Join.change,and_bit,Join.off _ hk]
  rcases binary v k with f|f <;> rw [f] <;> simp <;> omega

theorem emit_ok (hu : u < 2^m) (hv : v < 2^m) (h : Apart m u v)
    (q : ones m v = p.L.q) (row : Fin p.L.R) :
    p.L.T.C (p.emit i a u v row) =
      ⟨row.val,i,p.L.field i,bitsOf (p.placed i (p.donor a u v)),bitsOf (p.placed i v),p.L.need⟩ := by
  apply p.L.emit_eq
  apply (mem_choices ..).mpr
  have b := p.donor_bound a u v hu hv
  exact ⟨p.placed_field i v hv,(p.placed_count i v hv).trans q,
    fun k e => ⟨p.placed_field i _ b k e,p.placed_apart i _ v (p.donor_apart a u v h) b k e⟩⟩

theorem shifted (k : Fin (m+d)) (hk : p.L.field i k = true) :
    bitsOf (p.placed i (p.donor a u v)) k =
      shiftBit (bitsOf (p.placed i u) k) (bitsOf (p.placed i v) k) (p.L.action a i k) := by
  rw [p.field,decide_eq_true_eq] at hk
  rw [p.placed_bit,p.placed_bit,p.placed_bit,p.action]
  apply Bool.eq_iff_iff.mpr
  rw [bit_one,donor,xor_bit,Join.change,and_bit,Join.off _ hk]
  simp only [← bit_cell]
  cases bit u ((p.order i).pos k.val) <;> cases bit v ((p.order i).pos k.val) <;>
    cases bit (p.shift a) ((p.order i).pos k.val) <;> decide

end MSSC.Edition2.Block.Sheet
