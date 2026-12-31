import MSSC.PackRowRead
import MSSC.PackJoinBound

/-! Summing canonical row counts over all admissible second masks.
A free position is a position outside the second mask. -/
namespace MSSC.Edition2.Masks
open Binary Rows MSSC.Edition2.Suffix Covering.Quota

theorem off_zero (n j v : Nat) :
    gather n (Suffix.flip n j) v = 0 ↔ (v%2^n) &&& j = v%2^n := by
  rw [← sub_iff (Nat.mod_lt _ (Nat.two_pow_pos _))]
  have b (i : Nat) (hi : i < n) : cell (v%2^n) i = cell v i :=
    mod_cell (by rw [Nat.mod_mod]) i hi
  constructor
  · intro e i hi
    rw [b i hi]
    have t := flip_bit j hi
    by_cases a : cell (Suffix.flip n j) i = 1
    · rw [← gather_bit v hi a,e]
      simp [cell]
    · have := binary v i;omega
  · intro h
    apply ext (gather_lt ..) (Nat.two_pow_pos _)
    intro l hl
    obtain ⟨i,hi,a,rfl⟩ := place hl
    rw [gather_bit _ hi a]
    have t := flip_bit j hi
    have c := h i hi
    rw [b i hi] at c
    rw [show cell 0 (ones i (Suffix.flip n j)) = 0 by simp [cell]]
    omega

namespace Outer

def frame (z : Zone) (w e t j : Nat) : Orbit :=
  ⟨z.n+w,e,t,z.n,Suffix.flip z.n j⟩
def mask (z : Zone) (w e t a : Nat) := act (z.n+w) e a t % 2^z.n
def total (z : Zone) (w e t : Nat) (f : Orbit → Nat) :=
  nsum (fun j => if ones z.n j = z.j then f (frame z w e t j) else 0) (2^z.n)
def kernels (z : Zone) (w e t : Nat) := total z w e t fun p => 2^(p.t-p.degree)
def rows (z : Zone) (w e t : Nat) := total z w e t fun p => 2^p.height

theorem mask_lt (z : Zone) (w e t a : Nat) : mask z w e t a < 2^z.n :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem popcount (n : Nat) (f : Nat → Bool) :
    (List.range n).countP f = nsum (fun i => if f i then 1 else 0) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ,List.countP_append,ih,nsum]

theorem count (z : Zone) (w e t j : Nat) :
    2^(t-(frame z w e t j).degree) =
    nsum (fun a => if mask z w e t a &&& j = mask z w e t a then 1 else 0) (2^t) := by
  have k := (frame z w e t j).multiplicity
  rw [popcount] at k
  refine Eq.trans k.symm ?_
  apply nsum_congr
  intro a _
  simp only [frame,Orbit.motion,mask,beq_iff_eq,off_zero]
  split <;> simp_all only [↓reduceIte]

theorem sum (z : Zone) (w e t : Nat) :
    kernels z w e t = nsum (fun a => Join.sumK z (mask z w e t a)) (2^t) := by
  unfold kernels total Join.sumK
  rw [sum_swap (fun a j => if ones z.n j = z.j ∧ mask z w e t a &&& j = mask z w e t a
    then 1 else 0)]
  apply nsum_congr
  intro j _
  by_cases h : ones z.n j = z.j
  · simp only [h,↓reduceIte,true_and]
    exact count z w e t j
  · simp [h,sum_const]

theorem row_price (z : Zone) (w e t : Nat) :
    rows z w e t * 2^t = kernels z w e t * 2^(z.i+z.l) := by
  unfold rows kernels total
  rw [← mul_sum,← mul_sum]
  apply nsum_congr
  intro j _
  split
  next h =>
    let p := frame z w e t j
    have size : p.width = z.i+z.l := by
      change ones z.n (Suffix.flip z.n j) = _
      have b := flip_ones j z.n
      rw [h,Zone.n] at b
      rw [Zone.n]
      omega
    change 2^p.height * 2^p.t = 2^(p.t-p.degree) * 2^(z.i+z.l)
    rw [← Nat.pow_add,← Nat.pow_add,← size]
    have := p.dimension
    have := p.degree_le
    congr 1;omega
  next => simp

theorem masks (n a : Nat) : nsum (fun j => if ones n j = a then 1 else 0) (2^n) = ways n a := by
  have u := tally_eq n (fun y => if weight y == a then 1 else 0)
  rw [Site.weight_mass] at u
  apply Int.ofNat_inj.mp
  rw [nsum_cast,← u]
  apply tally_congr
  intro j hj
  simp [weight_num hj,apply_ite Nat.cast]

theorem empty (z : Zone) : Join.sumK z 0 = ways z.n z.j := by
  simp [Join.sumK,masks]

end Outer
end MSSC.Edition2.Masks
