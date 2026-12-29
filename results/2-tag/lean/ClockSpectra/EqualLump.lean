import ClockSpectra.EqualLumpParse
/-! Equal-incidence production pairs with at least one concentrated row. -/
namespace ClockSpectra.EqualLump
open Profile (Rules)
open DoubleLump
variable {P : Rules}

abbrev Domain (P : Rules) :=
  Balanced P ∧ ¬(∀ i, arity P i = 1)

def approved (P : Rules) : Bool :=
  decide (∀ i, arity P i ≠ 1) && scan P initial (order P) (rows P)

theorem branch (h : Domain P) : if approved P then Good P initial else Bad P initial := by
  have hv := valid h.1
  by_cases ht : ∀ i, arity P i ≠ 1
  · have he : Together P initial (order P) (rows P) := fun i => lumped h.1 (ht i)
    simpa [approved,ht] using scan_correct hv he
  rw [approved,decide_eq_false ht,Bool.false_and]
  by_cases ha : arity P false = 1
  · have hb : arity P true ≠ 1 := fun e => h.2 (fun i => by cases i <;> assumption)
    exact mixed_bad hv (split h.1 ha) (lumped h.1 hb)
  · have hb : arity P true = 1 := by
      apply Classical.byContradiction;intro e
      exact ht (fun i => by cases i <;> assumption)
    exact mixed_bad hv (split h.1 hb) (lumped h.1 ha)

def classify (P : Rules) (h : Domain P) : Label :=
  if ha : approved P then
    Good.classify (P:=P) (by have hh := branch h;rw [ha] at hh;exact hh) h.1.1
  else .I

theorem classify_correct (h : Domain P) : HasClass P (classify P h) := by
  unfold classify
  split
  next => exact Good.classify_correct _ _
  next ha =>
    have he := branch h
    rw [ite_eq_right ha] at he
    exact he.classI (valid h.1)

def recognize (P : Rules) : Option Label :=
  if h : Domain P then some (classify P h) else none

theorem recognize_sound {c : Label} (h : recognize P = some c) : HasClass P c := by
  unfold recognize at h
  split at h
  next he => cases h;exact classify_correct he
  next => contradiction

theorem split_only (h : Balanced P) (hn : recognize P = none) : ∀ i, arity P i = 1 := by
  apply Classical.byContradiction
  intro e
  rw [recognize,dite_eq_left (show Domain P from ⟨h,e⟩)] at hn
  contradiction
end ClockSpectra.EqualLump
