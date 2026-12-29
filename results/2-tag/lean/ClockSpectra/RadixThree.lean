import ClockSpectra.RadixThreeMean
import ClockSpectra.RadixThreeSlope
import ClockSpectra.Exceptional
import ClockSpectra.NoneraseChecks

/-! The remaining length-three tables above a radix pair. -/
namespace ClockSpectra.RadixThree
open Profile Pump

def acc : Triple := ([1],[0,0],[0,2,2])
def bcc : Triple := ([1],[0,0],[1,2,2])

theorem acc_class : HasClass (table acc) .I := by
  apply NonErase.normalize_back (t := (1,0))
  have e : NonErase.normalize (table acc) (1,0) = back (table expanding) := by
    funext i
    match i with
    | 0 | 1 | 2 => rfl
  rw [e]
  exact Exceptional.reverse_class expanding_class

theorem bcc_class : HasClass (table bcc) .I := by
  apply NonErase.normalize_back (t := (0,1))
  have e : NonErase.normalize (table bcc) (0,1) = back (table linear) := by
    funext i
    match i with
    | 0 | 1 | 2 => rfl
  rw [e]
  exact Exceptional.reverse_class linear_class

def casesList : List Triple := [expanding,linear,same,acc,bcc]

theorem cases_sound {t : Triple} (h : t ∈ casesList) : HasClass (table t) .I := by
  simp only [casesList,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact expanding_class
  · exact linear_class
  · exact same_class
  · exact acc_class
  · exact bcc_class

def check (P : Rules) : Bool := decide (raw P ∈ casesList)

theorem check_sound {P : Rules} (h : check P = true) : HasClass P .I := by
  have he := cases_sound (t := raw P) (of_decide_eq_true h)
  rw [raw_spec] at he
  exact he

end ClockSpectra.RadixThree
