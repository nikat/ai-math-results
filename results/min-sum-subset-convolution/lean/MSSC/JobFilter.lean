import MSSC.Jobs
import MSSC.RoleValues
import MSSC.ReplayRows

/-! Each job starts with its own cells and chooses its own coordinates.
The proof handles arbitrary role permutations and allows a different
schedule of trials in every job. -/
namespace MSSC.Covering
open Mixed Cells RAM

variable {n : Nat}

abbrev Selector {n : Nat} (r : Cut n → Int) :=
  List Tint → Groups (Cut n) → List (Trial r)

def selected {r : Cut n → Int} (p : Policy) (choose : Selector r) : Groups (Cut n) :=
  (histograms n).flatMap fun q =>
    (jobsFor n q (p (orderedType q))).flatMap fun j =>
      (passes (choose q j) j).1

def Complete {r : Cut n → Int} (p : Policy) (choose : Selector r) : Prop :=
  ∀ q ∈ histograms n, ∀ j ∈ jobsFor n q (p (orderedType q)),
    finish (choose q j) j = (passes (choose q j) j).1

theorem selected_spec {r : Cut n → Int} {p : Policy} {choose : Selector r}
    (ok : Complete p choose) :
    (∀ c ∈ selected p choose, (∀ x ∈ c, Legal x) ∧ (c.map r).sum = 0) ∧
    (∀ x, Legal x → r x = 0 → x ∈ (selected p choose).flatten) := by
  constructor
  · intro c hc
    obtain ⟨q,hq,k⟩ := List.mem_flatMap.mp hc
    obtain ⟨j,hj,hc⟩ := List.mem_flatMap.mp k
    rw [←ok q hq j hj] at hc
    apply finish_spec _ _ _ c hc
    intro d hd
    apply (taskCover n p).legal d
    rw [←jobs_flatten]
    exact List.mem_flatten.mpr ⟨j,List.mem_flatMap.mpr ⟨q,hq,hj⟩,hd⟩
  · intro x hx hz
    have hit := (taskCover n p).complete x hx
    rw [←jobs_flatten] at hit
    obtain ⟨d,hd,hx⟩ := List.mem_flatten.mp hit
    obtain ⟨j,hj,hd⟩ := List.mem_flatten.mp hd
    obtain ⟨q,hq,hj⟩ := List.mem_flatMap.mp hj
    have keep := finish_keeps (choose q j) j x (List.mem_flatten.mpr ⟨d,hd,hx⟩) hz
    rw [ok q hq j hj] at keep
    obtain ⟨c,hc,hx⟩ := List.mem_flatten.mp keep
    exact List.mem_flatten.mpr ⟨c,List.mem_flatMap.mpr
      ⟨q,hq,List.mem_flatMap.mpr ⟨j,hj,hc⟩⟩,hx⟩

variable (β : Nat) (f g : Table n)

def jobTrials (k : Nat) (h : Table n) : Selector (residual β f g k h) :=
  fun q j => Greedy.trials (shiftedInputForm β f g k h (sortRoles q)) j

theorem jobTrials_complete (p : Policy) (k : Nat) (h : Table n) :
    Complete p (jobTrials β f g k h) :=
  fun _ _ _ _ => (Greedy.complete _ _).2

def survivors (p : Policy) (k : Nat) (h : Table n) :=
  selected p (jobTrials β f g k h)

theorem survivors_spec (p : Policy) (k : Nat) (h : Table n) :
    (∀ c ∈ survivors β f g p k h, (∀ x ∈ c, Legal x) ∧
      (c.map (residual β f g k h)).sum = 0) ∧
    (∀ x, Legal x → residual β f g k h x = 0 →
      x ∈ (survivors β f g p k h).flatten) :=
  selected_spec (jobTrials_complete β f g p k h)

end MSSC.Covering
