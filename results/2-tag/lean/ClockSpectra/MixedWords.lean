import ClockSpectra.TraceWords

/-! Section counts for two cross-copies in each rule. The copies of
letter 1 occupy opposite stripes and the copies of letter 0 share a
stripe. Copying symbols can occur anywhere in the two rules. -/
namespace ClockSpectra.Trace
variable {P : Rules}

def MixedSteps (H : Family) (u v : Nat) : Prop :=
  ∀ k l m, H k l m → ∃ x z t : Nat,
    H x k t ∧ H z k t ∧ x+z = 2*l ∧ 2*t = m+u*k+v*l ∧ x%2 = 0 ∧ z%2 = 0

private theorem mixed_counts (hc : P 2 = [2]) (ha : (P 0).count 0 = 0)
    (hx : (P 0).count 1 = 2) (hy : (P 1).count 0 = 2) (hb : (P 1).count 1 = 0)
    (w : Word) : (w.flatMap P).count 0 = 2*w.count 1 ∧
    (w.flatMap P).length = w.length + extraA P*w.count 0 + extraB P*w.count 1 := by
  have he := length_counts (P 0)
  have hf := length_counts (P 1)
  rw [ha,hx] at he
  rw [hy,hb] at hf
  have h₁ : extraA P + 1 = (P 0).length := by unfold extraA; omega
  have h₂ : extraB P + 1 = (P 1).length := by unfold extraB; omega
  induction w with
  | nil => simp
  | cons i w ih =>
    simp only [List.flatMap_cons,List.count_append,List.length_append,List.count_cons,
      List.length_cons,beq_iff_eq,Nat.mul_add]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp [-List.length_flatMap,hc,ha,hy] <;> omega

private def mixedSide : Side := fun k _ x y => x%2 = 0 ∧ y = k

theorem mixed_steps (hc : P 2 = [2]) (ha : (P 0).count 0 = 0)
    (hx : (P 0).count 1 = 2) (hy : (P 1).count 0 = 2) (hb : (P 1).count 1 = 0)
    (hs : (stripe false (P 0)).count 1 = 1) (ht : (stripe false (P 1)).count 0 % 2 = 0) :
    MixedSteps (identities P) (extraA P) (extraB P) := by
  have law : StripeLaw P mixedSide := by
    intro i x
    unfold mixedSide
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · have he := Binary.count_stripe 0 (P 0)
      have hf := Binary.count_stripe 1 (P 0)
      rw [ha] at he
      rw [hx] at hf
      change _ ∧ _ = 1
      cases x <;> omega
    · have he := Binary.count_stripe 0 (P 1)
      have hf := Binary.count_stripe 1 (P 1)
      rw [hy] at he
      rw [hb] at hf
      change _ ∧ _ = 0
      cases x <;> omega
    · rw [hc]; cases x <;> exact ⟨rfl,rfl⟩
  have add : Additive mixedSide := by
    unfold Additive mixedSide
    constructor <;> intros <;> omega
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
  obtain ⟨he,hf⟩ := mixed_counts hc ha hx hy hb w
  have hL := product_law law add w false
  have hR := product_law law add w true
  exact ⟨_,_,u.length,⟨u,rfl,hL.2,rfl,h1⟩,⟨v,rfl,hR.2,hlen.1,h2⟩,
    (Binary.count_stripe 0 r).trans he,hlen.2.trans hf,hL.1,hR.1⟩

end ClockSpectra.Trace
