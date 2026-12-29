import ClockSpectra.TraceFourRange
import ClockSpectra.TraceFourTerminal
import ClockSpectra.PeriodTable
import ClockSpectra.PeriodClass

/-!
# Complete one/four decision procedure

A zero span in a concentrated row is the infinite-descent certificate.
A nonzero span decreases strictly if the next row remains concentrated.
The terminating uniform case produces physically bounded action charts.
-/
namespace ClockSpectra.Trace.Four
variable {P : Rules}
namespace Stage
variable {s : Stage P} {z : Bool}

structure Answer (s : Stage P) where
  pass : Bool
  yes : pass = true → ∀ i, Ready P (s.u i)
  no : pass = false → ¬s.Odd

def reject (h : ¬s.Odd) : Answer s := ⟨false,by simp,fun _ => h⟩

def up (hs : s.q z = 4) (ans : Answer (descend hs)) : Answer s :=
  ⟨ans.pass,fun h => ready_up hs (ans.yes h),fun h ho => ans.no h (descend_odd hs ho)⟩

def terminal (s : Stage P) (h0 : s.q false ≠ 4) (h1 : s.q true ≠ 4) : Answer s :=
  if hu : ∀ x y, s.visit x y = 1 then
    ⟨true,fun _ => ready_terminal hu,by simp⟩
  else reject (by
    intro ho
    have hq := s.q_sum
    by_cases hs : s.q false = 2
    · exact hu (equal_forces_uniform (by intro x; cases x <;> omega) ho)
    obtain ⟨w,hw,hk⟩ := ho
    have hh := odd_impossible (s := s) (by intro x; cases x <;> omega) hw
    unfold k at hh
    omega)

def search (s : Stage P) (y : Bool) (hy : s.Simple y) (z : Bool)
    (hs : s.q z = 4) : Answer s :=
  if he : s.span z = 0 then reject (flat_unbounded hs hy he)
  else
    let t := descend hs
    let answer :=
      if hf : t.q false = 4 then search t z (simple_next hs) false hf
      else if ht : t.q true = 4 then search t z (simple_next hs) true ht
      else terminal t hf ht
    up hs answer
termination_by s.span z
decreasing_by
  · have := halved hs hy hf; omega
  · have := halved hs hy ht; omega

def start (s : Stage P) : Answer s :=
  let below := fun z (hs : s.q z = 4) =>
    let t := descend hs
    let answer :=
      if hf : t.q false = 4 then search t z (simple_next hs) false hf
      else if ht : t.q true = 4 then search t z (simple_next hs) true ht
      else terminal t hf ht
    up hs answer
  if hf : s.q false = 4 then below false hf
  else if ht : s.q true = 4 then below true ht
  else terminal s hf ht

end Stage

open PeriodTable

theorem no_odd (h : Pattern P) (hv : extraB P %2 = 1) (hn : ¬(initial h).Odd) :
    HasClass P .I := by
  apply no_consecutive
  rintro a b c d n ⟨u,_,_,hu,h₁⟩ ⟨v,_,_,hw,h₂⟩
  have h₃ := (Good.base h₁ h hv).2
  have h₄ := (Good.base h₂ h hv).2
  apply hn
  by_cases e : u.count 1 %2 = 1
  · exact ⟨u,h₁,e⟩
  · exact ⟨v,h₂,by omega⟩

def solve (h : Pattern P) : {c : Label // HasClass P c} :=
  if hv : extraB P %2 = 1 then
    let ans := Stage.start (initial h)
    if ha : ans.pass = true then
      let hb : ∀ i, Bounded P (P i) := fun i => (ans.yes ha i).1
      let chart := build3 P hb (fun i => (ans.yes ha i).2)
      ⟨chart.classify,chart.classify_correct hb⟩
    else ⟨.I,no_odd h hv (ans.no (by simp [ha]))⟩
  else ⟨.I,exclusion h (.inl (by have := h.right_extra; omega))⟩

def classify (h : Pattern P) : Label := (solve h).val

theorem classify_correct (h : Pattern P) : HasClass P (classify h) := (solve h).property

end ClockSpectra.Trace.Four

