import MSSC.PackDisjointMass
import MSSC.PackLocalScore

/-! At zero address the first two pair counts cost one multinomial.
Use this exact bound before taking any Cartesian powers. -/
namespace MSSC.Edition2.Binary.Site
open Mask Covering.Quota

def mass (i j l : Nat) := ways (i+j+l) i * ways (j+l) l

theorem mass_pos (i j l : Nat) : 0 < mass i j l :=
  Nat.mul_pos ((ways_pos ..).mpr (by omega)) ((ways_pos ..).mpr (by omega))

theorem pairs_le {m : Nat} {P Q : Addr m → Addr m → Bool}
    (h : ∀ x y, P x y = true → Q x y = true) : pairs P ≤ pairs Q := by
  apply sum_mono
  intro x
  apply sum_mono
  intro y
  split
  next good => rw [ite_eq_left (h x y good)]; exact Int.le_refl _
  next => split <;> omega

theorem pairs_nonneg {m : Nat} (P : Addr m → Addr m → Bool) : 0 ≤ pairs P := by
  have zero : pairs (n:=m) (fun _ _ => false) = 0 := by simp [pairs,Suffix.sum_zero]
  exact Int.le_trans (Int.le_of_eq zero.symm) (pairs_le fun _ _ h => by contradiction)

theorem donor_zero (i j l : Nat) :
    pairs (donorTest i j l (zeroAddr (i+j+l))) ≤ ↑(mass i j l) := by
  rw [mass,← legal_mass]
  apply pairs_le
  intro x y h
  simp only [donorTest,legal,disjoint,Bool.and_eq_true] at h ⊢
  exact ⟨⟨h.1.1.1.1,h.1.1.2⟩,h.1.2⟩

theorem paired_zero {m : Nat} (x y : Addr m) :
    prod (check paired) (zeroAddr m) x y = prod (check distinct) (zeroAddr m) x y := by
  induction x with
  | nil => cases y; rfl
  | cons b x ih =>
    cases y with
    | cons c y => rw [zeroAddr,prod,prod,ih]; rfl

theorem left_zero (i j l : Nat) :
    pairs (leftTest i l (zeroAddr (i+j+l))) = ↑(mass i j l) := by
  rw [mass,← legal_mass]
  have eq : leftTest i l (zeroAddr (i+j+l)) = legal i l := by
    funext x y
    rw [leftTest,paired_zero,legal,disjoint]
  rw [eq]

theorem donor_pos (i j l : Nat) : 0 < donorWeight i j l := by
  have a (x : Nat) : 0 < (2*(x*x))^x := by
    by_cases z : x = 0
    · simp [z]
    exact Nat.pow_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
  apply Nat.mul_pos _ (Nat.mul_pos (a i) (a l))
  by_cases z : j = 0
  · simp [z]
  apply Nat.pow_pos
  unfold blankWeight
  split
  · decide
  next => exact Nat.mul_pos (by omega) (by omega)

end MSSC.Edition2.Binary.Site
