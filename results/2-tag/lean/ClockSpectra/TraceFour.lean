import ClockSpectra.TraceOdd
import ClockSpectra.TraceFourEqual

/-!
# Necessary incidence and stripe conditions for the one/four case

The parity of the copying gap in the rule with four upper letters
must be even, and its two stripes must each contain an even number
of the repeated letter. The proofs use only identity counts.
-/
namespace ClockSpectra.Trace.Four

structure Pattern (P : Rules) : Prop where
  copy : P 2 = [2]
  aa : (P 0).count 0 = 0
  ab : (P 0).count 1 = 1
  ba : (P 1).count 0 = 4
  bb : (P 1).count 1 = 0

variable {P : Rules} {s : Side}

theorem Pattern.left_extra (h : Pattern P) : extraA P = (P 0).count 2 := by
  have he := length_counts (P 0)
  rw [h.aa,h.ab] at he
  unfold extraA
  omega

theorem Pattern.right_extra (h : Pattern P) :
    extraB P = 3 + (P 1).count 2 := by
  have he := length_counts (P 1)
  rw [h.ba,h.bb] at he
  unfold extraB
  omega

theorem expansions (h : Pattern P) (w : Word) :
    (w.flatMap P).count 0 = 4 * w.count 1 ∧
    (w.flatMap P).count 1 = w.count 0 ∧
    (w.flatMap P).length = w.length + extraA P * w.count 0 + extraB P * w.count 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have ha := length_counts (P 0)
    have hb := length_counts (P 1)
    rw [h.aa,h.ab] at ha
    rw [h.ba,h.bb] at hb
    simp only [List.flatMap_cons,List.count_append,List.length_append,List.count_cons,
      List.length_cons,beq_iff_eq,Nat.mul_add]
    have he := h.left_extra
    have hf := h.right_extra
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp [-List.length_flatMap,h.copy,h.aa,h.ab,h.ba,h.bb] <;> omega

theorem identity_steps (h : Pattern P) (hs : StripeLaw P s) (ha : Additive s) :
    Steps (identities P) (extraA P) (extraB P) s := by
  rintro _ _ _ ⟨w,rfl,rfl,rfl,hw⟩
  let r := w.flatMap P
  let u := stripe false r
  let v := stripe true r
  have h0 : ClockSpectra.parity r = false := hw.2 []
  have h1 : Realizes P (u.flatMap P) zero := by
    unfold u
    rw [← sweep_stripe]; exact realizes_step hw false
  have h2 : Realizes P (v.flatMap P) zero := by
    unfold v
    rw [← sweep_stripe]; exact realizes_step hw true
  have hlen : v.length = u.length ∧ 2*u.length = r.length := by
    unfold u v
    have h' := stripe_lengths r
    simp [ClockSpectra.parity] at h0
    omega
  obtain ⟨he,hf,hg⟩ := expansions h w
  exact ⟨_,_,_,_,u.length,⟨u,rfl,rfl,rfl,h1⟩,⟨v,rfl,rfl,hlen.1,h2⟩,
    (Binary.count_stripe 0 r).trans he,(Binary.count_stripe 1 r).trans hf,
    hlen.2.trans hg,product_law hs ha w false,product_law hs ha w true⟩


private theorem copied {s : Side} (h : Pattern P) (hs : s 0 0 0 0) (x : Bool) :
    s ([(2 : Fin 3)].count 0) ([(2 : Fin 3)].count 1)
      ((stripe x (P 2)).count 0) ((stripe x (P 2)).count 1) := by
  rw [h.copy]
  cases x <;> exact hs

theorem shapes (h : Pattern P) :
    ((stripe false (P 1)).count 0 % 2 = 1 ∧ StripeLaw P odd) ∨
    ((stripe false (P 1)).count 0 % 2 = 0 ∧ (StripeLaw P concentrated ∨ StripeLaw P equal)) := by
  have ha := Binary.count_stripe 0 (P 0)
  have hb := Binary.count_stripe 0 (P 1)
  rw [h.aa] at ha
  rw [h.ba] at hb
  by_cases h₁ : (stripe false (P 1)).count 0 % 2 = 1
  · left
    refine ⟨h₁,fun i x => ?_⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · change (stripe x (P 0)).count 0 % 2 = 0
      cases x <;> omega
    · change (stripe x (P 1)).count 0 % 2 = 1
      cases x <;> omega
    · exact copied h (s := odd) rfl x
  · right
    refine ⟨by omega,?_⟩
    by_cases h₂ : (stripe false (P 1)).count 0 = 2
    · right
      intro i x
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · change (stripe x (P 0)).count 0 = 0
        cases x <;> omega
      · change (stripe x (P 1)).count 0 = 2
        cases x <;> omega
      · exact copied h (s := equal) rfl x
    · left
      intro i x
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · change (stripe x (P 0)).count 0 % 4 = 0
        cases x <;> omega
      · change (stripe x (P 1)).count 0 % 4 = 0
        cases x <;> omega
      · exact copied h (s := concentrated) rfl x

theorem exclusion (h : Pattern P)
    (hn : (P 1).count 2 % 2 = 1 ∨ (stripe false (P 1)).count 0 % 2 = 1) :
    HasClass P .I := by
  apply no_consecutive
  intro k l i j n hk hi
  have hv := h.right_extra
  rcases shapes h with ⟨_,hs⟩|⟨hr,hs|hs⟩
  · have step := identity_steps h hs (by unfold Additive odd; constructor <;> intros <;> omega)
    have := odd_split step hk
    have := odd_split step hi
    omega
  · have step := identity_steps h hs (by unfold Additive concentrated; constructor <;> intros <;> omega)
    have ht : extraB P % 2 = 0 := by omega
    have := concentrated_case step ht hk
    have := concentrated_case step ht hi
    omega
  · have step := identity_steps h hs (by unfold Additive equal; constructor <;> intros <;> omega)
    have ht : extraB P % 2 = 0 := by omega
    have hp : 0 < extraB P := by omega
    have := equal_case step ht hp hk
    have := equal_case step ht hp hi
    omega

end ClockSpectra.Trace.Four
