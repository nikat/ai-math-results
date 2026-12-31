import MSSC.ButterflyPair
import MSSC.ButterflyData

/-! Execute one stage on a subcube, leaving any subsequent blocks for
the same loop. Splitting the array in two is a proof device only. -/
namespace MSSC.RAM.Flow.Butterfly
open Suffix

variable {n d r p a H W w : Nat} {m : Mem} {b : Bin}

theorem blocks (lin : Linear b) (dim : n = d+1+r)
    {x : Cube n} (small : Small w x) (arr : Holds m p (level b d x))
    (z : m 2 = 0) (o : m 3 = 1) (size : m 12 = ↑(2^d : Nat))
    (cnt : m 16 = ↑(a+2^r : Nat)) (ptr : m 18 = p)
    (far : 64 ≤ p) (last : Addr H W (p+2^n)) (rem : Addr H W (a+2^r))
    (bits : n+w+2 ≤ W) :
    ∃ t, Iter H W 16 2 (pair b) m t (2^r*(9*2^d+7)) ∧
      t 16 = a ∧ t 18 = ↑(p+2^n : Nat) ∧ Holds t p (level b (d+1) x) ∧
      (∀ j, (j < 16 ∨ 22 < j) → (j < p ∨ p+2^n ≤ j) → t j = m j) := by
  induction r generalizing n m p a with
  | zero =>
    rw [Nat.add_zero] at dim
    subst n
    cases x with
    | fork l h =>
      rw [level_fork b (Nat.le_refl _) l h,Holds.fork] at arr
      have both := level_bound lin small d
      rw [level_fork b (Nat.le_refl _) l h,Small.fork] at both
      have bound := level_bound lin small (d+1)
      rw [level_full,Cube.transform,Small.fork] at bound
      rw [level_full,level_full] at both arr
      have eq : p+2^(d+1) = p+2^d+2^d := by rw [Nat.pow_succ]; omega
      rw [eq] at last
      obtain ⟨t,ev,left,next,vals,keep⟩ :=
        pair_eval b z o size cnt ptr far last (rem.down (j:=a) (by omega))
          (arr.2.zip_data arr.1 both.2 both.1 bound.2 (by omega) (by omega) bits)
      rw [eq,level_full,Cube.transform,Nat.pow_zero,Nat.one_mul]
      refine ⟨_,ev,left,next,Holds.fork.mpr ⟨?_,Holds.zip b arr.2 arr.1 vals⟩,?_⟩
      · exact arr.1.frame (fun j hj lt => keep j (by omega) (by omega))
      · exact fun j hj out => keep j hj (by omega)
  | succ r ih =>
    rw [Nat.add_succ] at dim
    subst n
    cases x with
    | fork l h =>
      rw [level_fork b (by omega) l h,Holds.fork] at arr
      rw [Small.fork] at small
      have len : p+2^(d+1+r+1) = p+2^(d+1+r)+2^(d+1+r) := by
        rw [Nat.pow_succ _ (d+1+r)]; omega
      have split : a+2^(r+1) = a+2^r+2^r := by rw [Nat.pow_succ]; omega
      rw [split] at cnt rem
      rw [len] at last
      obtain ⟨u,first,c₁,p₁,lo,k₁⟩ := ih rfl small.1 arr.1 z o size cnt ptr far
        (last.down (Nat.le_add_right ..)) rem (by omega)
      have top := arr.2.frame (t:=u) (fun j hj _ => k₁ _ (by omega) (by omega))
      obtain ⟨t,second,c₂,p₂,hi,k₂⟩ :=
        ih rfl small.2 top ((k₁ 2 (by omega) (by omega)).trans z)
          ((k₁ 3 (by omega) (by omega)).trans o)
          ((k₁ 12 (by omega) (by omega)).trans size) c₁ p₁ (Nat.le_trans far (Nat.le_add_right ..))
          last (rem.down (Nat.le_add_right ..)) (by omega)
      rw [level_fork b (by omega) l h,len,Nat.pow_succ _ r,Nat.mul_two (2^r),Nat.add_mul]
      refine ⟨_,first.trans second,c₂,p₂,Holds.fork.mpr ⟨?_,hi⟩,?_⟩
      · exact lo.frame (fun j hj lt => k₂ j (by omega) (by omega))
      · exact fun j hj out => (k₂ j hj (by omega)).trans (k₁ j hj (by omega))

end MSSC.RAM.Flow.Butterfly
