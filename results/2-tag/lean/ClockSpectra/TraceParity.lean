import ClockSpectra.TraceDeep

/-!
# The parity test at depth two

The degree congruence detects a failure of parity agreement between
the four second-level stripes. When the first split is balanced,
only four singletons survive the test.
-/
namespace ClockSpectra.Trace.Four
variable {P : Rules} {w : Word}

theorem mul_same {i j : Nat} (h : i%4 = j%4) (a : Nat) :
    (a*i)%4 = (a*j)%4 := by rw [Nat.mul_mod,h,← Nat.mul_mod]

theorem mul_cancel {i j v : Nat} (hv : v%2 = 1) (h : (v*i)%4 = (v*j)%4) :
    i%4 = j%4 := by
  rw [m4,m4 v j] at h
  rcases (show v%4 = 1 ∨ v%4 = 3 by omega) with he|he <;> rw [he] at h <;> omega

theorem Good.mixed (hw : Good P w) (h : Pattern P) (hv : extraB P % 2 = 1)
    (hr : (stripe false (P 1)).count 0 % 2 = 0) (hm : total P % 2 = 1) :
    (degree P w + extraB P*w.count 0)%4 = (2*w.length)%4 := by
  rw [hw.relation h hv hr]
  have he := m2 (total P) (w.count 1)
  rw [hm] at he
  have := hw.base h hv
  omega

private theorem sibling {a b : Word} (h : Pattern P) (hv : extraB P % 2 = 1)
    (hr : (stripe false (P 1)).count 0 % 2 = 0) (hm : total P % 2 = 1)
    (ha : Good P a) (hb : Good P b) (hl : a.length = b.length)
    (hx : a.count 0 % 4 = b.count 0 % 4) : a.count 1 % 4 = b.count 1 % 4 := by
  have hf := ha.mixed h hv hr hm
  have hg := hb.mixed h hv hr hm
  have he := mul_same hx (extraA P)
  have hj := mul_same hx (extraB P)
  unfold degree at hf hg
  apply mul_cancel hv
  omega

theorem Good.split (hw : Good P w) (h : Pattern P) (hv : extraB P % 2 = 1)
    (hr : (stripe false (P 1)).count 0 % 2 = 0) (hm : total P % 2 = 1) :
    w.length % 2 = 0 := by
  let a := subword P w false
  let b := subword P w true
  have ha : Good P a := hw.step false
  have hb : Good P b := hw.step true
  have hl : 2*a.length = degree P w := hw.len h false
  have hj : 2*b.length = degree P w := hw.len h true
  have hx : a.count 0 % 4 = b.count 0 % 4 := by
    rcases shapes h with ⟨_,_⟩|⟨_,hs|hs⟩
    · omega
    · have hf := product_law hs (by unfold Additive concentrated; constructor <;> intros <;> omega) w
      exact Eq.trans (hf false) (Eq.symm (hf true))
    · have hf := product_law hs (by unfold Additive equal; constructor <;> intros <;> omega) w
      exact congrArg (·%4) (Eq.trans (hf false) (Eq.symm (hf true)))
  have hz := sibling h hv hr hm ha hb (by omega) hx
  have hy : a.count 1 + b.count 1 = w.count 0 :=
    (Binary.count_stripe 1 _).trans (expansions h w).2.1
  have ht := ha.base h hv
  have hf := hw.mixed h hv hr hm
  have he := m4 (extraB P) (w.count 0)
  rcases (show extraB P % 4 = 1 ∨ extraB P % 4 = 3 by omega) with hg|hg <;>
    rw [hg] at he <;> omega

theorem Good.balanced (hw : Good P w) (h : Pattern P) (hv : extraB P % 2 = 1)
    (hr : (stripe false (P 1)).count 0 = 2) (hm : ∀ x, row P x % 2 = 0) :
    w.length % 2 = 0 := by
  have hs : StripeLaw P equal := by
    rcases shapes h with ⟨_,_⟩|⟨_,hs|hs⟩
    · omega
    · have he := hs 1 false
      unfold concentrated at he
      omega
    · exact hs
  let a := subword P w false
  have ha : Good P a := hw.step false
  have hx : a.count 0 = 2*w.count 1 :=
    product_law hs (by unfold Additive equal; constructor <;> intros <;> omega) w false
  have ht : total P%2 = 0 := by
    unfold total
    have := hm false
    have := hm true
    omega
  have hf := ha.relation h hv (by omega)
  have hj := m2 (total P) (a.count 1)
  rw [ht] at hj
  have hd : degree P a % 4 = 0 := by
    have he : degree P a % 4 = _ := hw.visit h hv false
    have := neither h (by omega) hm w false false
    omega
  have hk : a.count 0 % 4 = 0%4 := mul_cancel hv (by rw [Nat.mul_zero]; omega)
  have := hw.base h hv
  omega

end ClockSpectra.Trace.Four

namespace ClockSpectra.Trace.Four
variable {P : Rules}

def fails (P : Rules) : Bool := decide
  ((P 1).count 2 % 2 = 1 ∨ (stripe false (P 1)).count 0 % 2 = 1 ∨
   total P % 2 = 1 ∨ ((stripe false (P 1)).count 0 = 2 ∧
     (row P false ≠ 1 ∨ row P true ≠ 1)))

theorem fails_sound (h : Pattern P) (hf : fails P = true) : HasClass P .I := by
  by_cases hn : (P 1).count 2 % 2 = 1 ∨ (stripe false (P 1)).count 0 % 2 = 1
  · exact exclusion h hn
  have hv : extraB P % 2 = 1 := by rw [h.right_extra]; omega
  have hr : (stripe false (P 1)).count 0 % 2 = 0 := by omega
  have hh : ∀ w, Good P w → w.length % 2 = 0 := by
    intro w hw
    by_cases hm : total P % 2 = 1
    · exact hw.split h hv hr hm
    unfold fails at hf
    obtain ha|hb|hc|⟨hs,ht⟩ := of_decide_eq_true hf
    · omega
    · omega
    · contradiction
    apply hw.balanced h hv hs
    have he := Binary.count_stripe 0 (P 1)
    rw [h.ba] at he
    have hf : row P false + _ = _ := visit_sum h 1 false
    have hg : row P true + _ = _ := visit_sum h 1 true
    unfold total at hm
    intro x
    cases x <;> omega
  apply no_consecutive
  rintro k l i j n ⟨w,_,_,hw,hw'⟩ ⟨v,_,_,hv,hv'⟩
  have := hh w hw'
  have := hh v hv'
  omega

end ClockSpectra.Trace.Four
