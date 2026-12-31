import MSSC.PackDispatchRun
import MSSC.PackMaskReadCell
import MSSC.PackRoundCounts

/-! Genuine cuts have a common destination and weight throughout
the stationary address set. The tags cancel exactly on this set. -/
namespace MSSC.Edition2.Dense
open Block Contraction FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p)

def Pattern.Sound (v : Pattern p) :=
  ∀ c u, Suffix.Union v.n (v.A c u) (v.B c u) (v.T c)

namespace Trial
variable (t : Trial) (o : Output) (l : Leg) (c : v.Place) (a : v.Address) (u : v.Part)

def data : Rounds.DataSet v.cellCount v.cutCount :=
  fun q k => ((t.X (v.A q k)).1,(t.Y (v.B q k)).1,(t.Z (v.T q)).1)

def dest :=
  match l with
  | .x => v.A c u
  | .y => v.B c u
  | .z => match o with
    | .cell => c.val
    | .union => v.T c

def mass := (t.Z (v.T c)).2 * t.gate c.val * ((t.X (v.A c u)).2 * (t.Y (v.B c u)).2)

def contribution (j : Nat) :=
  if Rounds.pass (data v t) t.cs c u ∧ dest v o l c u = j then mass v t c u else 0

theorem fixed (format : p.Format) (h : v.maskMotion c a.val = 0) :
    v.donor c a u = v.A c u := by
  rw [v.donor_motion format (v.stationary a h),h,Nat.xor_zero]

theorem cancel (format : p.Format) (sound : v.Sound) (h : v.maskMotion c a.val = 0) :
    t.passed v c a u ↔ Rounds.pass (data v t) t.cs c u := by
  unfold passed event item
  rw [fixed v c a u format h]
  exact Tags.exact_record t.good _ _ _ _ _ _ _ _ (sound c u)

theorem stationary (format : p.Format) (sound : v.Sound) (h : v.maskMotion c a.val = 0)
    (j : Nat) : t.term v o l c a u j = contribution v t o l c u j := by
  have eq : label v o l c a u = dest v o l c u := by
    cases l <;> first | rfl | exact fixed v c a u format h
  have wt : t.weight v c a u = mass v t c u := by rw [weight,fixed v c a u format h]; rfl
  simp only [term,contribution,v.stationary a h,true_and,cancel v t c a u format sound h,
    eq,wt,and_comm]

def refund (j : Nat) :=
  if v.maskMotion c a.val = 0 then 0 else -t.term v o l c a u j

theorem added (format : p.Format) (sound : v.Sound) (j : Nat) :
    t.term v o l c a u j + refund v t o l c a u j =
    if v.maskMotion c a.val == 0 then contribution v t o l c u j else 0 := by
  by_cases e : v.maskMotion c a.val = 0
  · simp [refund,e,stationary v t o l c a u format sound e]
  · simp [refund,e];omega

end Trial
end MSSC.Edition2.Dense
