import ClockSpectra.Coverage
import ClockSpectra.Extra
import ClockSpectra.Special
import ClockSpectra.Remaining
import ClockSpectra.Mixed
import ClockSpectra.TraceSplit
import ClockSpectra.EqualSplit
import ClockSpectra.OddSink

/-! A unified executable interface. An unresolved table gives none.
Whenever the procedure answers, it determines membership for every mask.
-/
namespace ClockSpectra.Decision
open Profile
variable {P : Rules} {c : Label}

def extra : Stage := ⟨Extra.check,Extra.check_sound⟩
def mixed : Stage where
  run P := if Trace.Mixed.test P then some .I else none
  sound := by
    intro P c h
    split at h
    next he => cases h; exact Trace.Mixed.test_sound he
    next => contradiction

def connectedStage := (WeightList.stage ledger_sound).renamed.renamed
def doubleSplit : Stage := ⟨Trace.SplitDouble.recognize,Trace.SplitDouble.recognize_sound⟩
def equalSplit : Stage := ⟨EqualSplit.recognize,EqualSplit.recognize_sound⟩
def lowerOdd : Stage where
  run P := if OddSink.check P then some .I else none
  sound := by
    intro P c h
    split at h
    next he => cases h; exact OddSink.check_sound he
    next => contradiction

def source := doubleSplit.thenTry (equalSplit.thenTry lowerOdd)
def onConnected : Stage where
  run P := if Pump.connected P then connectedStage.run P else none
  sound := by
    intro P c h
    split at h
    next => exact connectedStage.sound h
    next => contradiction

def smallTables := finiteTests
def tailStage := extra.renamed.thenTry (source.renamed.thenTry (smallTables.renamed.thenTry onConnected))
def main := basic.thenTry (mixed.renamed.thenTry tailStage)

def solve (P : Rules) := main.run P
theorem solve_sound (h : solve P = some c) : HasClass P c := main.sound h

structure Unresolved (P : Rules) : Prop extends Residual P where
  reducible : Pump.connected P = false
  noMixed : ∀ i j, Trace.Mixed.test (NonErase.normalize P (i,j)) = false
  noSource : ∀ i j, source.run (NonErase.normalize P (i,j)) = none
  pending : ∀ i j, Extra.check (NonErase.normalize P (i,j)) = none

theorem unresolved (h : solve P = none) : Unresolved P := by
  simp only [solve,main,tailStage,thenTry_none] at h
  have r := basic_none h.1
  have disc : Pump.connected P = false := by
    apply Bool.eq_false_iff.mpr
    intro hc
    have bad := h.2.2.2.2.2
    apply WeightList.stage_complete ledger_sound coverage r hc
    simpa only [onConnected,hc,ite_true,connectedStage] using bad
  refine ⟨r,disc,?_,renamed_none h.2.2.2.1,renamed_none h.2.2.1⟩
  intro i j
  have hh := renamed_none h.2.1 i j
  simpa [mixed] using hh

theorem alternatives (h : solve P = none) :
    (∃ i, (P i).count i = 2) ∨ ∃ i j k, FeedingPair P i j k :=
  (unresolved h).toResidual.alternatives (unresolved h).reducible

theorem complete_of (ok : ¬Unresolved P) : ∃ c, solve P = some c ∧ HasClass P c := by
  cases he : solve P with
  | none => exact False.elim (ok (unresolved he))
  | some l => exact ⟨l,rfl,solve_sound he⟩

theorem irreducible (h : Pump.connected P = true) : ∃ c, solve P = some c ∧ HasClass P c :=
  complete_of fun r => Bool.false_ne_true (r.reducible.symm.trans h)

def classifyConnected (P : Rules) (h : Pump.connected P = true) : Label :=
  (solve P).get (by
    obtain ⟨l,he,_⟩ := irreducible h
    rw [he]
    rfl)

theorem classifyConnected_correct (h : Pump.connected P = true) :
    HasClass P (classifyConnected P h) := by
  obtain ⟨l,he,hc⟩ := irreducible h
  have eq : classifyConnected P h = l := by
    apply Option.some.inj
    exact (Option.some_get _).trans he
  rw [eq]
  exact hc

theorem erasing {i} (h : P i = []) : ∃ c, solve P = some c ∧ HasClass P c :=
  complete_of fun r => r.nonempty i h
theorem small (h : ∀ i, (P i).length ≤ 2) : ∃ c, solve P = some c ∧ HasClass P c :=
  complete_of fun r => by obtain ⟨i,hi⟩ := r.long; exact Nat.not_le_of_gt hi (h i)
theorem double {i} (h : P i = [i,i]) : ∃ c, solve P = some c ∧ HasClass P c :=
  complete_of fun r => r.noDoubling i h
theorem closed {i j} (h : NonErase.CriticalPair P i j) :
    ∃ c, solve P = some c ∧ HasClass P c :=
  complete_of fun r => r.noPair i j h

def contains (P : Rules) (x : MaskInput) : Option Bool :=
  (solve P).map fun l => MaskInput.contains l x

theorem contains_correct {x : MaskInput} {b : Bool} (h : contains P x = some b) :
    b = true ↔ spectrum P x.stream := by
  obtain ⟨l,hl,rfl⟩ := Option.map_eq_some_iff.mp h
  exact MaskInput.contains_iff_spectrum (solve_sound hl) x

end ClockSpectra.Decision
