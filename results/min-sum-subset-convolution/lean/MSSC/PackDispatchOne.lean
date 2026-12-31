import MSSC.PackDispatchInput
import MSSC.PackDispatchCostPass
import MSSC.ProfileTapeWorker

/-! Live arrays use the actual number of cells of the split
cover. Pay for the split multiplicity in time and space. -/
namespace MSSC.Edition2.Profile.Fixed.Order
noncomputable section
variable {D : Design} {c digit : ℕ} {F : Fixed D c digit} (v : Order F)

theorem cells_load : v.cells ≤ v.profile.cellLoad :=
  v.profile.dispatch_cells v.slots v.ok 0

theorem cells_time : v.cells ≤ v.profile.passCost digit := by
  apply v.cells_load.trans
  apply Nat.le_trans _ (v.profile.pass_dispatch digit)
  rw [Sample.dispatchPrice]
  exact (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

theorem cells_space (hc : 2 ≤ c) : v.cells ≤ F.dispatchSpace v.profile.n := by
  apply v.cells_load.trans
  apply (v.profile.space_cells hc (F.sized _ rfl)).trans
  rw [dispatchSpace,budget_add]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans
    (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))

end
end MSSC.Edition2.Profile.Fixed.Order

namespace MSSC.Edition2.Profile.Fixed
noncomputable section
open MSSC.Edition2.Dense MSSC.Edition2.Dense.Contraction

variable {D : Design} {c digit : ℕ} (F : Fixed D c digit)

def Single : Prop :=
  ∀ {I : Type} {S : Scope I} {v : I → Order F}, Order.Input S v →
    ∀ (l : Leg) {X Y Z : I → Parcel.Feed},
    Parcel.Source S (fun i => (v i).profile.n) X →
    Parcel.Source S (fun i => (v i).profile.n) Y →
    Parcel.Source S (fun i => (v i).profile.n) Z →
    ∀ {B : I → ℕ}, Reads S B → Poly S.n B → (∀ i, 0 < B i) →
    (∀ i, Evidence.Admissible (v i).profile.n (B i) (X i) (Y i) (Z i)) →
    ∀ {dest : I → ℕ}, Reads S S.h → Reads S dest →
    (∀ i, 80 ≤ S.h i) → (∀ i j, j < 80 → S.data i j = 0) →
    (∀ i, S.h i + F.reserve (v i).profile.n ≤ dest i) →
    ∃ f, Increment S dest (fun i => 2^(v i).profile.n)
      (fun i => ((v i).profile.passCost digit + 1)*2^(2*Rounds.h (v i).profile.n)) f ∧
      ∀ i j, 0 ≤ f i j ∧ (0 < f i j ↔
        let p := (v i).profile.pattern (v i).slots (v i).ok (v i).profile.t
        ∃ a : p.Place, ∃ u : p.Part,
          Evidence.gap (X i) (Y i) (Z i) (p.A a u) (p.B a u) (p.T a) = 0 ∧
          Evidence.output l (p.A a u) (p.B a u) (p.T a) = j ∧
          0 < Evidence.weight (X i) (Y i) (Z i) (p.A a u) (p.B a u) (p.T a))

end
end MSSC.Edition2.Profile.Fixed
