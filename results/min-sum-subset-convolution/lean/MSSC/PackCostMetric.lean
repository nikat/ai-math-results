import MSSC.PackZeroScore
import MSSC.PackMixedMap

/-! A comparison between a score and a true number of records
persists through zero-address replacement and block products. -/
namespace MSSC.Edition2.Binary
open Mask Site RAM.Flow.Butterfly

structure Cost (n : Nat) where
  score : Metric n
  records : Addr n → Int
  scale : Nat
  positive : 0 < scale
  nonneg : ∀ x, 0 ≤ records x
  bound : ∀ x, records x * ↑scale ≤ score.f x

namespace Cost
variable {n m t : Nat}

def special (u : Cost n) (A : Addr t → Addr n) (zero : A (zeroAddr t) = zeroAddr n)
    (v : Nat) (pos : 0 < v) (le : u.records (zeroAddr n) ≤ ↑v) : Cost t where
  score := u.score.special A (v*u.scale) (Nat.mul_pos pos u.positive)
  records a := u.records (A a)
  scale := u.scale
  positive := u.positive
  nonneg := fun _ => u.nonneg _
  bound := by
    intro a
    simp only [Metric.special]
    split
    next e =>
      rw [(offset_zero_iff _).mp e,zero,Int.natCast_mul]
      exact Int.mul_le_mul_of_nonneg_right le (Int.natCast_nonneg _)
    next => exact u.bound _

def pair (u : Cost n) (v : Cost m) : Cost (n+m) where
  score := u.score.pair v.score
  records a := u.records (low n m a) * v.records (high n m a)
  scale := u.scale*v.scale
  positive := Nat.mul_pos u.positive v.positive
  nonneg := fun _ => Int.mul_nonneg (u.nonneg _) (v.nonneg _)
  bound := by
    intro z
    have swap (a b c d : Int) : a*b*(c*d) = a*c*(b*d) := by ac_rfl
    rw [Int.natCast_mul,swap]
    exact Int.mul_le_mul (u.bound _) (v.bound _)
      (Int.mul_nonneg (v.nonneg _) (Int.natCast_nonneg _)) (u.score.nonneg _)

def constant (t : Nat) : Cost t :=
  ⟨Metric.constant t, fun _ => 1,1,by decide,fun _ => by decide,fun _ => Int.le_refl _⟩

def repeated (u : Cost n) : (b : Nat) → Cost (n*b)
  | 0 => constant 0
  | b+1 => (repeated u b).pair u

theorem score_repeated (u : Cost n) (b : Nat) :
    (u.repeated b).score = u.score.repeated b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change (u.repeated b).score.pair u.score = _
    rw [ih]
    rfl

theorem scale_repeated (u : Cost n) (b : Nat) :
    (u.repeated b).scale = u.scale^b := by
  induction b with
  | zero => rw [Nat.pow_zero]; rfl
  | succ b ih =>
    change (u.repeated b).scale*u.scale = _
    rw [ih,Nat.pow_succ]

theorem product_bound (u : Cost n) (v : Cost m) (b : Nat) {A : Addr t → Addr (n+m*b)}
    (good : (u.score.pair (v.score.repeated b)).Good A)
    (zero : A (zeroAddr t) = zeroAddr (n+m*b)) :
    2^(n+m*b) * (nonzero (fun i => (u.pair (v.repeated b)).records (A i)) *
      ↑(u.scale*v.scale^b : Nat)) ≤ (2^t-1)*4*(u.score.total*v.score.total^b) := by
  have t := price good zero (u.scale*v.scale^b) (u.pair (v.repeated b)).records
  rw [Metric.total_pair,Metric.total_repeated] at t
  apply t
  intro a
  have bound := (u.pair (v.repeated b)).bound a
  change _ * ↑(u.scale * (v.repeated b).scale : Nat) ≤
    (u.score.pair (v.repeated b).score).f a at bound
  rw [score_repeated,scale_repeated] at bound
  exact bound

end Cost
end MSSC.Edition2.Binary
