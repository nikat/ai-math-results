import MSSC.JobFilter

/-!
Interface between independently filtered jobs and integer replay. The
uncorrected special case below is executable even without a mask plan.
For general replay rows the interface requires agreement only on genuine
support. Their multiplicities and spurious hits are unrestricted.
-/
namespace MSSC.Covering
open Mixed Cells RAM Mask
variable {n : Nat} {β : Nat} {f g : Table n}

theorem replay_of_support {p : Policy} {R : ReplaySchedule n}
    (matchRows : ∀ k, k ≤ β → ∀ h : Table n,
      (∀ x, Legal x → 0 ≤ residual β f g k h x) →
      Replays (R k h) (survivors β f g p k h)) :
    MomentRows β f g R := by
  intro k hk h pos
  have ok := matchRows k hk h pos
  obtain ⟨sound,kept⟩ := survivors_spec β f g p k h
  have good (c : ReplayRow (Cut n)) (hc : c ∈ R k h) (x : Cut n) (hx : x ∈ c.genuine) :
      Legal x ∧ residual β f g k h x = 0 := by
    have hit := (ok x).mp (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,hx⟩)
    obtain ⟨a,ha,hx⟩ := List.mem_flatten.mp hit
    obtain ⟨legal,sum⟩ := sound a ha
    exact ⟨legal _ hx,zeroMoment a (fun y hy => pos _ (legal _ hy)) sum _ hx⟩
  constructor
  · intro c hc
    refine ⟨fun x hx => (good c hc x hx).1,?_⟩
    rw [List.map_congr_left (g:=fun _ => (0 : Int)) (fun x hx => (good c hc x hx).2)]
    generalize c.genuine = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons,List.sum_cons,Int.zero_add,ih]
  · exact fun x hx hz => (ok x).mpr (kept x hx hz)

def directRow {α : Type} (c : List α) : ReplayRow α where
  bits := 0
  outer := Unit
  inner := Unit
  D₀ := fun _ _ => false
  D₁ := fun _ _ => false
  lin₀ := by intro a b i; rfl
  lin₁ := by intro a b i; rfl
  B := (fun _ => false,fun _ => false)
  J := (fun _ => false,fun _ => false)
  eta := .nil
  kernel := fun _ => isTrue ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  hits := fun _ => c

theorem directRow_count {α : Type} (c : List α) (test : α → Bool) :
    (directRow c).corrected test = ↑(c.filter test).length := by
  rw [ReplayRow.corrected_eq]
  change 1 * (↑(c.filter test).length : Int) = _
  exact Int.one_mul _

def directReplay (β : Nat) (f g : Table n) (p : Policy) : ReplaySchedule n :=
  fun k h => (survivors β f g p k h).map directRow

theorem directReplay_valid (β : Nat) (f g : Table n) (p : Policy) :
    MomentRows β f g (directReplay β f g p) := by
  apply replay_of_support (p:=p)
  intro k _ h _ x
  rw [directReplay,List.map_map]
  change x ∈ ((survivors β f g p k h).map id).flatten ↔ _
  rw [List.map_id]

theorem directReplay_correct (p : Policy) (hf : Bounded β f) (hg : Bounded β g) :
    result β (replayReport β f g (directReplay β f g p)) = reference f g :=
  (directReplay_valid β f g p).correct hf hg

end MSSC.Covering
