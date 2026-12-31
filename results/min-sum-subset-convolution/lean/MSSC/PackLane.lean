import MSSC.PackCarry
import MSSC.ExactDivides
import MSSC.FuseInput

/-! Put the ordinary suffix below the group index. Matching the
ordinary layer is equivalent to a disjoint partition of its target.
One cyclic convolution now treats every ordinary width. -/
namespace MSSC.Edition2.Suffix
open ExactFilter Kron RAM.Flow.FuseK

def insert (d x : Nat) (u : Int) := (x:Int)+(↑(2^d:Nat))*u

variable {d x y z : Nat} (u v w : Int) (Q : Nat)

theorem drop_high (h : hit (2^d*Q) (insert d x u + insert d y v - insert d z w) = true) :
    (x+y)%2^d = z%2^d := by
  have a := refine_hit h
  rw [hit_iff,insert,insert,insert,
    show (x:Int)+↑(2^d:Nat)*u+(y+↑(2^d:Nat)*v) = ↑(x+y:Nat)+↑(2^d:Nat)*(u+v) by
      rw [Int.mul_add,Int.natCast_add]; omega,
    Int.add_mul_emod_self_left,Int.add_mul_emod_self_left,←Int.natCast_emod,←Int.natCast_emod] at a
  exact Int.natCast_inj.mp a

theorem drop_low (d : Nat) (h : x+y = z) :
    hit (2^d*Q) (insert d x u + insert d y v - insert d z w) = hit Q (u+v-w) := by
  have a : insert d x u + insert d y v - insert d z w = ↑(2^d:Nat)*(u+v-w) := by
    subst z
    simp only [insert,Int.natCast_add,Int.mul_sub,Int.mul_add]
    omega
  rw [a]
  apply Bool.eq_iff_iff.mpr
  have p : (↑(2^d:Nat):Int) ≠ 0 := Int.natCast_ne_zero.mpr (Nat.ne_of_gt (Nat.two_pow_pos d))
  simp only [hit,decide_eq_true_eq,← Int.natCast_dvd_natCast,Int.dvd_natAbs,Int.natCast_mul,
    Int.mul_dvd_mul_iff_left p]

theorem insert_hit (hx : x < 2^d) (hy : y < 2^d) (hz : z < 2^d)
    (layer : ones d x + ones d y = ones d z) :
    hit (2^d*Q) (insert d x u + insert d y v - insert d z w) = true ↔
      hit Q (u+v-w) = true ∧ Union d x y z := by
  constructor
  · intro h
    have eq := (drop_high u v w Q h).trans (Nat.mod_eq_of_lt hz)
    obtain ⟨e,split⟩ := exact x y hx hy hz eq layer
    rw [drop_low u v w Q d e] at h
    exact ⟨h,split⟩
  · rintro ⟨h,split⟩
    have e := of_union x y split
    rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hz] at e
    rwa [drop_low u v w Q d e]

def empty (n : Nat) : Word (2^0) n := fun _ => ⟨0,by decide⟩

theorem empty_weight (n : Nat) : suffixWeight (empty n) = 0 := by
  simp [suffixWeight,Kron.tally]
  induction n with
  | zero => rfl
  | succ n ih => simpa only [List.ofFn_succ,List.sum_cons,Nat.zero_add] using ih

theorem empty_disjoint (n : Nat) : suffixDisjoint (empty n) (empty n) (empty n) :=
  fun _ j => Fin.elim0 j

end MSSC.Edition2.Suffix
