import Geometry
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {L c d z : Int} {x : Axis}

theorem free_window (hL : L ≥ 51) (x y : Axis) :
    ∃ d : Int, 0 ≤ d ∧ d+10 ≤ L ∧ x.gap d 10 ∧ y.gap d 10 := by
  have H : ∀ a b e f : Int, ∃ d : Int, 0 ≤ d ∧ d+10 ≤ L ∧
      sep d 10 a ∧ sep d 10 b ∧ sep d 10 e ∧ sep d 10 f := by
    intro a b e f
    by_cases h0 : sep 0 10 a ∧ sep 0 10 b ∧ sep 0 10 e ∧ sep 0 10 f
    · exact ⟨0, by omega, by omega, h0⟩
    by_cases h1 : sep 10 10 a ∧ sep 10 10 b ∧ sep 10 10 e ∧ sep 10 10 f
    · exact ⟨10, by omega, by omega, h1⟩
    by_cases h2 : sep 20 10 a ∧ sep 20 10 b ∧ sep 20 10 e ∧ sep 20 10 f
    · exact ⟨20, by omega, by omega, h2⟩
    by_cases h3 : sep 30 10 a ∧ sep 30 10 b ∧ sep 30 10 e ∧ sep 30 10 f
    · exact ⟨30, by omega, by omega, h3⟩
    refine ⟨40, by omega, by omega, ?_⟩
    unfold sep at *
    omega
  obtain ⟨d,h,h',ha,ht,hb,hu⟩ := H x.a x.t y.a y.t
  exact ⟨d,h,h',⟨ha,ht⟩,hb,hu⟩

def cut1 (c d : Int) := if d < c then c-2 else c
def cut2 (c d : Int) := if d < c then d else d+2

theorem commute (gd : sep d 10 z) (gc : sep c 7 z) (disj : d+10 ≤ c ∨ c+7 ≤ d) :
    sep (cut1 c d) 7 (dn d z) ∧
    sep (cut2 c d) 8 (up (cut1 c d) (dn d z)) ∧
    up (cut2 c d) (up (cut1 c d) (dn d z)) = up c z := by
  unfold sep at *
  unfold dn up cut1 cut2
  (repeat' split) <;> omega

theorem Axis.square (gd : x.gap d 10) (gc : x.gap c 7) (disj : d+10 ≤ c ∨ c+7 ≤ d) :
    (x.drop d).gap (cut1 c d) 7 ∧
    ((x.drop d).lift (cut1 c d)).gap (cut2 c d) 8 ∧
    ((x.drop d).lift (cut1 c d)).lift (cut2 c d) = x.lift c := by
  obtain ⟨a,b,e⟩ := commute gd.1 gc.1 disj
  obtain ⟨a',b',e'⟩ := commute gd.2 gc.2 disj
  exact ⟨⟨a,a'⟩,⟨b,b'⟩, by simp only [lift,drop,e,e']⟩

theorem Axis.coincide (gd : x.gap d 10) (gc : x.gap c 7) (h : ¬(d+10 ≤ c ∨ c+7 ≤ d)) :
    x.lift d = x.lift c := by
  simp only [gap,sep,lift,mk.injEq,up,true_and,and_true] at *
  (repeat' split) <;> omega
end Grundy
