import ClockSpectra.TraceWords

/-! Counts for the equal-incidence critical pair. Each productive token
contributes one copy of both productive letters to the full expansion.
The split token contributes one productive letter per stripe, and the
joined token contributes an even number to each stripe. -/
namespace ClockSpectra.Trace

def EqualSteps (H : Family) (u v : Nat) : Prop :=
  ∀ k l m, H k l m → ∃ x y z w t : Nat,
    H x y t ∧ H z w t ∧ x+z = k+l ∧ y+w = k+l ∧
    2*t = m+u*k+v*l ∧ (x+y)%2 = k%2 ∧ (z+w)%2 = k%2

variable {P : Rules}

private theorem equal_expansions (copy : P 2 = [2])
    (aa : (P 0).count 0 = 1) (ab : (P 0).count 1 = 1)
    (ba : (P 1).count 0 = 1) (bb : (P 1).count 1 = 1) (w : Word) :
    (w.flatMap P).count 0 = w.count 0 + w.count 1 ∧
    (w.flatMap P).count 1 = w.count 0 + w.count 1 ∧
    (w.flatMap P).length = w.length + extraA P * w.count 0 + extraB P * w.count 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have ha := length_counts (P 0)
    have hb := length_counts (P 1)
    rw [aa,ab] at ha
    rw [ba,bb] at hb
    have he : (P 0).length = extraA P + 1 := by unfold extraA; omega
    have hf : (P 1).length = extraB P + 1 := by unfold extraB; omega
    simp only [List.flatMap_cons,List.count_append,List.length_append,List.count_cons,
      List.length_cons,beq_iff_eq,Nat.mul_add]
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl <;>
      simp [-List.length_flatMap,copy,aa,ab,ba,bb] <;> omega

theorem equal_steps (copy : P 2 = [2])
    (aa : (P 0).count 0 = 1) (ab : (P 0).count 1 = 1)
    (ba : (P 1).count 0 = 1) (bb : (P 1).count 1 = 1)
    (split : (stripe false (P 0)).count 0 + (stripe false (P 0)).count 1 = 1)
    (joined : (stripe false (P 1)).count 0 + (stripe false (P 1)).count 1 ≠ 1) :
    EqualSteps (identities P) (extraA P) (extraB P) := by
  have hs : StripeLaw P (pairedA true) := by
    intro i t
    rcases (by decide : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2) i with rfl|rfl|rfl
    · have h₁ := (Binary.count_stripe 0 (P 0)).trans aa
      have h₂ := (Binary.count_stripe 1 (P 0)).trans ab
      change ((stripe t (P 0)).count 0 + (stripe t (P 0)).count 1)%2 = 1
      cases t <;> omega
    · have h₁ := (Binary.count_stripe 0 (P 1)).trans ba
      have h₂ := (Binary.count_stripe 1 (P 1)).trans bb
      change ((stripe t (P 1)).count 0 + (stripe t (P 1)).count 1)%2 = 0
      cases t <;> omega
    · rw [copy]
      cases t <;> rfl
  have ha : Additive (pairedA true) := by
    refine ⟨rfl,?_⟩
    intro a b i j c d k l hx hy
    simp [pairedA] at hx hy ⊢
    omega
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
  obtain ⟨he,hf,hg⟩ := equal_expansions copy aa ab ba bb w
  exact ⟨_,_,_,_,u.length,⟨u,rfl,rfl,rfl,h1⟩,⟨v,rfl,rfl,hlen.1,h2⟩,
    (Binary.count_stripe 0 r).trans he,(Binary.count_stripe 1 r).trans hf,
    hlen.2.trans hg,product_law hs ha w false,product_law hs ha w true⟩

end ClockSpectra.Trace

