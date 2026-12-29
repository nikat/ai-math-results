import ClockSpectra.PeriodTests
import ClockSpectra.Classification

/-!
# Exact classification from bounded faithful translation charts

Only the pulse and two low suffixes need to be tested. No production
product with a faithful tail chart can act by global complementation.
-/
namespace ClockSpectra.PeriodTable.ShiftChart
open Profile Same
variable {P : Rules} (C : ShiftChart P) (hb : ∀ i, Bounded P (P i))

def full : Mask := fun _ => true
def flipBlock {d : Nat} (x : Block d) : Block d :=
  ⟨x.val.map (!·),by simp [x.property]⟩

theorem flipList (l : List Bool) (p : Mask) :
    add (putList l p) full = putList (l.map (!·)) (add p full) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    funext i
    cases i with
    | zero => simp [putList,add,full,prepend]
    | succ n => exact congrFun ih n

include C in
theorem no_full : ¬ spectrum P full := by
  intro h
  obtain ⟨_,w,_,hw⟩ := (suffix_member_iff P full).mp ⟨full,h,rfl⟩
  obtain ⟨x,_,_⟩ := put_surj C.d zero
  have t : XorMode (C.Tq (C.offsetSum id w x)) full := by
    intro p
    have e : put (C.send id w x) (C.Tq (C.offsetSum id w x) p) =
        put (flipBlock x) (add p full) :=
      ((C.physical id w x p).symm.trans (op_realizes true hw (put x p))).trans
        (flipList _ _)
    exact (put_eq e).2
  let i := C.offsetSum id w x
  have ht : C.Tq i ⋆ C.Tq i = id := by
    funext p j
    change C.Tq (C.offsetSum id w x) (C.Tq (C.offsetSum id w x) p) j = p j
    rw [t,t]
    simp [add]
  rw [C.Tq_add] at ht
  have he := C.Tq_faithful ht
  have hz : C.offsetSum id w x = 0 := show i = 0 by omega
  have hh := congrFun (t zero) 0
  simp [hz,C.Tq_zero,zero,full,add] at hh

include hb in
theorem low_iff (a b : Bool) :
    C.suffixTest a b = true ↔ spectrum P (prepend false (low a b)) := by
  rw [C.suffix_iff hb]
  constructor
  · rintro ⟨j,hj⟩
    exact (spectrum_iff_length ..).mpr ⟨_,(interleaving ..).mpr ⟨j,rfl,hj,hj⟩⟩
  · intro h
    exact (suffix_member_iff ..).mp ⟨_,h,rfl⟩

def classify : Label :=
  if C.pulseTest then
    if C.suffixTest true false then
      if C.suffixTest false true then .V else .III
    else .II
  else .I

include hb in
theorem classify_correct : HasClass P C.classify := by
  obtain ⟨l,h,_⟩ := classification_three P
  have hf := C.no_full
  have hp := (C.pulse_iff hb).trans (h pulse)
  have h₁ := (C.low_iff hb true false).trans (h _)
  have h₂ := (C.low_iff hb false true).trans (h _)
  rw [h] at hf
  suffices e : C.classify = l by rw [e];exact h
  unfold classify
  cases l with
  | IV | VI | VII => exact False.elim (hf fun _ => rfl)
  | I =>
    have hn : C.pulseTest ≠ true := fun he => (by decide : true ≠ false) (hp.mp he 0)
    simp [hn]
  | II =>
    have he := hp.mpr (fun _ => rfl)
    have hn : C.suffixTest true false ≠ true := fun h => (by decide : true ≠ false) (h₁.mp h 0)
    simp [he,hn]
  | III =>
    have he := hp.mpr (fun _ => rfl)
    have ha := h₁.mpr (by intro j; cases j <;> rfl)
    have hn : C.suffixTest false true ≠ true := fun h => (by decide : true ≠ false) (h₂.mp h 0)
    simp [he,ha,hn]
  | V => simp [hp.mpr (fun _ => rfl),h₁.mpr (fun _ => rfl),h₂.mpr (fun _ => rfl)]

end ClockSpectra.PeriodTable.ShiftChart

