import MSSC.PackRowBound

/-! Group representatives in batches of power-of-two size. Every
batch has the same live length. When the capacity exceeds the
number of cosets there is just one short batch. -/
namespace MSSC.Edition2.Masks
open Binary Covering.Quota Rows

namespace Orbit
variable (p : Orbit) (u : Nat)

def chunks := 2^(p.height-u)
def live := 2^(min p.height u)
def global (b i : Nat) := i+p.live u*b
def batch (j : Nat) := j / p.live u
def localRow (j : Nat) := j % p.live u

theorem chunks_pos : 0 < p.chunks u := Nat.two_pow_pos _
theorem live_pos : 0 < p.live u := Nat.two_pow_pos _
theorem live_le : p.live u ≤ 2^u :=
  Nat.pow_le_pow_right (by decide) (Nat.min_le_right _ _)

theorem partition : p.chunks u * p.live u = 2^p.height := by
  rw [chunks,live,← Nat.pow_add,show p.height-u+min p.height u=p.height by omega]

theorem global_lt {b i : Nat} (hb : b < p.chunks u) (hi : i < p.live u) :
    p.global u b i < 2^p.height := by
  have a := Nat.mul_le_mul_left (p.live u) hb
  rw [Nat.mul_succ,Nat.mul_comm (p.live u) (p.chunks u),p.partition] at a
  unfold global;omega

theorem batch_lt {j : Nat} (hj : j < 2^p.height) : p.batch u j < p.chunks u := by
  rw [batch,Nat.div_lt_iff_lt_mul (p.live_pos u),p.partition]
  exact hj

theorem local_lt (j : Nat) : p.localRow u j < p.live u := Nat.mod_lt _ (p.live_pos u)

theorem global_id (j : Nat) : p.global u (p.batch u j) (p.localRow u j) = j :=
  Nat.mod_add_div _ _

theorem batch_id (b : Nat) {i : Nat} (hi : i < p.live u) :
    p.batch u (p.global u b i) = b := by
  rw [batch,global,Nat.add_mul_div_left _ _ (p.live_pos u),Nat.div_eq_of_lt hi,Nat.zero_add]

theorem local_id (b : Nat) {i : Nat} (hi : i < p.live u) :
    p.localRow u (p.global u b i) = i := by
  rw [localRow,global,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi]

theorem capacity : p.chunks u * 2^u ≤ 2^p.height + 2^u := by
  by_cases h : p.height ≤ u
  · rw [chunks,Nat.sub_eq_zero_of_le h,Nat.pow_zero,Nat.one_mul]
    exact Nat.le_add_left _ _
  have a : p.live u = 2^u := by rw [live,Nat.min_eq_right (by omega)]
  exact Nat.le_trans (Nat.le_of_eq (by rw [← a,p.partition])) (Nat.le_add_right ..)

end Orbit

namespace Outer
variable (z : Zone) (w e t u : Nat)

def batches := total z w e t (fun p => p.chunks u)

theorem capacity : batches z w e t u * 2^u ≤
    rows z w e t + ways z.n z.j*2^u := by
  unfold batches rows total
  rw [← masks,← mul_sum,← mul_sum,← sum_add]
  apply sum_mono
  intro j _
  split
  · simp only [Nat.one_mul]
    exact Orbit.capacity ..
  · simp

theorem batch_of_rows {c : Nat} (h : rows z w e t ≤ c * ways z.n z.j * 2^(z.i+z.l-t)) :
    batches z w e t u ≤ (1+c)*ways z.n z.j*2^(z.i+z.l-t-u) := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos u)
  have cap := capacity z w e t u
  rw [Nat.mul_assoc,← Nat.pow_add,Nat.add_mul,Nat.one_mul,Nat.add_mul]
  refine Nat.le_trans cap ?_
  rw [Nat.add_comm (rows ..)]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    (Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))

end Outer
end MSSC.Edition2.Masks
