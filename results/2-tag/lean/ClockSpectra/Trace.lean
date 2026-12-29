import ClockSpectra.TraceUniformGcd

/-! Executable tests for oriented nonclosed critical pairs over
a copier. Label 2 denotes the copier. The two mixed pairs are resolved
for every placement and every positive total number of copier symbols.
The one/four test solves the balanced case including the positive
class via an identity-length gcd. It also gives necessary parity
conditions in the concentrated case. -/
namespace ClockSpectra.Trace

def excludes (P : Rules) : Bool :=
  decide (P 2 = [2] ∧ (P 1).count 1 = 0 ∧
    (((P 0).count 0 = 1 ∧ 0 < (P 0).count 2 + (P 1).count 2 ∧
      (((P 0).count 1 = 1 ∧ (P 1).count 0 = 2) ∨
       ((P 0).count 1 = 2 ∧ (P 1).count 0 = 1))) ∨
     ((P 0).count 0 = 0 ∧ (P 0).count 1 = 1 ∧ (P 1).count 0 = 4 ∧
      Four.fails P = true)))

theorem excludes_sound {P : Rules} (h : excludes P = true) : HasClass P .I := by
  unfold excludes at h
  obtain ⟨hc,hb,hs⟩ := of_decide_eq_true h
  rcases hs with ⟨ha,hp,hm⟩|⟨ha,hx,hy,hn⟩
  · exact trace_odd P hc ha hb hp hm
  · exact Four.fails_sound ⟨hc,ha,hx,hy,hb⟩ hn

def uniform (P : Rules) : Bool := decide
  (P 2 = [2] ∧ (P 0).count 0 = 0 ∧ (P 0).count 1 = 1 ∧ (P 1).count 0 = 4 ∧
    (P 1).count 1 = 0 ∧ (stripe false (P 1)).count 0 = 2 ∧
    Four.row P false = 1 ∧ Four.row P true = 1 ∧
    3 < extraB P + 4*extraA P ∧ extraB P%2 = 1)

theorem uniform_sound {P : Rules} (h : uniform P = true) :
    HasClass P (Four.uniformClass P) := by
  unfold uniform at h
  obtain ⟨hc,ha,hb,hx,hy,hs,hf,hg,hp,hv⟩ := of_decide_eq_true h
  exact Four.Uniform.correct ⟨⟨hc,ha,hb,hx,hy⟩,hs,hf,hg,hp⟩ hv

def recognize (P : Rules) : Option Label :=
  if excludes P then some .I else if uniform P then some (Four.uniformClass P) else none

theorem recognize_sound {P : Rules} {c : Label} (h : recognize P = some c) :
    HasClass P c := by
  unfold recognize at h
  split at h
  next he => cases h; exact excludes_sound he
  next =>
    split at h
    next hu => cases h; exact uniform_sound hu
    next => contradiction

end ClockSpectra.Trace
