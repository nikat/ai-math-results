import ClockSpectra.EqualSplitArithmetic
import ClockSpectra.TraceOdd
import ClockSpectra.Profile

/-! Effective classification of the split / split equal-incidence pair
when the two productive rules have lengths of the same parity and at
least one has length greater than two. -/
namespace ClockSpectra.EqualSplit
open Trace

variable {P : Profile.Rules}

def separated (w : Word) := (stripe false w).count 0 + (stripe false w).count 1

def rows (P : Profile.Rules) : Bool :=
  decide (P 2 = [2] ∧
    (P 0).count 0 = 1 ∧ (P 0).count 1 = 1 ∧
    (P 1).count 0 = 1 ∧ (P 1).count 1 = 1 ∧
    separated (P 0) = 1 ∧ separated (P 1) = 1)

private theorem expansion (h : rows P = true) (w : Word) :
    (w.flatMap P).count 0 = w.count 0 + w.count 1 ∧
    (w.flatMap P).length = w.length + extraA P * w.count 0 + extraB P * w.count 1 := by
  obtain ⟨copy,aa,ab,ba,bb,_⟩ := of_decide_eq_true h
  have ha := length_counts (P 0)
  have hb := length_counts (P 1)
  rw [aa,ab] at ha
  rw [ba,bb] at hb
  have he : (P 0).length = extraA P + 1 := by unfold extraA; omega
  have hf : (P 1).length = extraB P + 1 := by unfold extraB; omega
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.flatMap_cons,List.count_append,List.length_append,List.count_cons,
      List.length_cons,beq_iff_eq,Nat.mul_add]
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl <;>
      simp [-List.length_flatMap,copy,aa,ba] <;> omega

private theorem split_law (h : rows P = true) : StripeLaw P splitA := by
  obtain ⟨copy,aa,ab,ba,bb,ha,hb⟩ := of_decide_eq_true h
  unfold separated at ha hb
  intro i x
  rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
  · have h₁ := (Binary.count_stripe 0 (P 0)).trans aa
    have h₂ := (Binary.count_stripe 1 (P 0)).trans ab
    change (stripe x (P 0)).count 0 + (stripe x (P 0)).count 1 = 1
    cases x <;> omega
  · have h₁ := (Binary.count_stripe 0 (P 1)).trans ba
    have h₂ := (Binary.count_stripe 1 (P 1)).trans bb
    change (stripe x (P 1)).count 0 + (stripe x (P 1)).count 1 = 1
    cases x <;> omega
  · rw [copy]
    cases x <;> rfl

theorem steps (h : rows P = true) : Steps (identities P) (extraA P) (extraB P) := by
  have hs := split_law h
  have ha : Additive splitA := by unfold Additive splitA; constructor <;> intros <;> omega
  rintro _ _ _ ⟨w,rfl,rfl,rfl,hw⟩
  let r := w.flatMap P
  let u := stripe false r
  let v := stripe true r
  have h0 : parity r = false := hw.2 []
  have h1 : Realizes P (u.flatMap P) zero := by
    unfold u
    rw [← sweep_stripe]; exact realizes_step hw false
  have h2 : Realizes P (v.flatMap P) zero := by
    unfold v
    rw [← sweep_stripe]; exact realizes_step hw true
  have hlen : v.length = u.length ∧ 2*u.length = r.length := by
    unfold u v
    have h' := stripe_lengths r
    simp [parity] at h0
    omega
  obtain ⟨he,hg⟩ := expansion h w
  have hx : u.count 0 + u.count 1 = w.count 0 + w.count 1 := product_law hs ha w false
  have hy : v.count 0 + v.count 1 = w.count 0 + w.count 1 := product_law hs ha w true
  have hz : u.count 0 + v.count 0 = w.count 0 + w.count 1 := (Binary.count_stripe 0 r).trans he
  exact ⟨_,_,u.length,⟨u,rfl,rfl,rfl,h1⟩,⟨v,by omega,by omega,hlen.1,h2⟩,hx,hlen.2.trans hg⟩

theorem classI (h : rows P = true) (hpar : (P 0).length%2 = (P 1).length%2)
    (hl : 2 < (P 0).length ∨ 2 < (P 1).length) : HasClass P .I := by
  have hs := steps h
  obtain ⟨_,aa,ab,ba,bb,_⟩ := of_decide_eq_true h
  have ha := length_counts (P 0)
  have hb := length_counts (P 1)
  rw [aa,ab] at ha
  rw [ba,bb] at hb
  apply no_consecutive
  intro k l i j n h₁ h₂
  by_cases he : extraA P = extraB P
  · rw [← he] at hs
    have hdiv : extraA P ∣ n := ⟨_,hs.constant h₁⟩
    have hdiv' : extraA P ∣ n+1 := ⟨_,hs.constant h₂⟩
    have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_iff_right hdiv).mpr hdiv')
    unfold extraA extraB at *
    omega
  · have hp : extraA P%2 = extraB P%2 := by unfold extraA extraB; omega
    have := hs.even he hp h₁
    have := hs.even he hp h₂
    omega

def recognize (P : Profile.Rules) : Option Label :=
  if rows P = true ∧ (P 0).length%2 = (P 1).length%2 ∧
      (2 < (P 0).length ∨ 2 < (P 1).length)
  then some .I else none

theorem recognize_sound {c : Label} (h : recognize P = some c) : HasClass P c := by
  unfold recognize at h
  split at h
  next hs => cases h; exact classI hs.1 hs.2.1 hs.2.2
  next => contradiction

theorem recognize_complete (h : rows P = true) (hp : (P 0).length%2 = (P 1).length%2)
    (hl : 2 < (P 0).length ∨ 2 < (P 1).length) : recognize P = some .I := by
  simp [recognize,h,hp,hl]

end ClockSpectra.EqualSplit

