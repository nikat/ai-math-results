import MSSC.PackDispatchUniformRun
import MSSC.PackPassExecute

/-! The full address width defines the true cells. During selection
only the active prefix of that address changes. -/
namespace MSSC.Edition2.Profile.Fixed.Order
noncomputable section
open MSSC.Edition2.Dense MSSC.Edition2.Dense.Contraction

variable {D : Design} {c digit : ℕ} {F : Fixed D c digit}
    (v : Order F)

def full : Pattern F.base.sheet :=
  v.profile.pattern v.slots v.ok v.profile.t

theorem full_n : v.full.n = v.profile.n := v.profile.full_length
theorem full_k : v.full.cutCount = v.profile.K :=
  v.profile.dispatch_cuts v.slots v.ok _

theorem full_sound : v.full.Sound := by
  intro a u
  rw [v.full_n]
  exact (Pattern.Coverage.sound v.profile v.slots v.ok v.profile.t a u).2.2

theorem full_point (j : ℕ) : v.full.round j = (v.dispatch j).v := by
  unfold Pattern.round
  rw [v.full_k,v.full_n]
  rfl

theorem full_last :
    (v.dispatch (Rounds.jMax v.profile.n v.profile.K)).v = v.full := by
  have eq : v.tau (Rounds.jMax v.profile.n v.profile.K) = v.profile.t :=
    Rounds.tau_last _ _ v.profile.t_log2
  change v.profile.pattern v.slots v.ok _ = _
  rw [eq]
  rfl

def pass (B : ℕ) (X Y Z : Parcel.Feed) (pos : 0 < B)
    (ok : Evidence.Admissible v.profile.n B X Y Z) : Dense.Pass F.base.sheet where
  v := v.full
  B := B
  X := X
  Y := Y
  Z := Z
  good := v.full_n.symm ▸ ok
  sound := v.full_sound
  positive := pos
  short := by rw [v.full_k,v.full_n];exact v.profile.K_log2_le
  cap := by rw [v.full_k];exact v.profile.t_log2

theorem price_cells : v.full.cellCount ≤ 3*v.profile.passCost digit :=
  v.cells_time.trans (Nat.le_mul_of_pos_left _ (by decide))

theorem space_cells (hc : 2 ≤ c) :
    Pass.need (F.dispatchSpace v.profile.n + 1) v.full.cellCount ≤ F.reserve v.profile.n := by
  have small : v.full.cellCount ≤ F.dispatchSpace v.profile.n := v.cells_space hc
  rw [Pass.need,reserve]
  have := Nat.zero_le (2^v.profile.n)
  omega

end
end MSSC.Edition2.Profile.Fixed.Order
