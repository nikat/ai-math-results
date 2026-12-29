module

public import OnlineTRP.Phase
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Deterministic selection of the next start

The objective is affine between finitely many knots. Its endpoint values
dominate the one-sided limits. Interpolation between consecutive knots proves
that minimizing the argument among the best knots gives the least maximizer
over the entire interval.
-/

@[expose] public section
noncomputable section
open scoped Classical

namespace OnlineTRP

variable {J : Type*}

def score (U N : Finset J) (w d c e : J → ℝ) (H R : ℝ) : ℝ :=
  (∑ i ∈ U, w i * oldScore H R (d i) (c i)) +
  (∑ i ∈ N, w i * freshScore H R (e i))

def knots (U N : Finset J) (d c e : J → ℝ) (H : ℝ) : Finset ℝ :=
  insert (2*H) (insert (3*H) (U.image (fun i => H + c i + d i) ∪
    U.image (fun i => B*(H+d i)/(B-V)) ∪ N.image (fun i => 2*B*e i/(B-V))))

def best (A : Finset ℝ) (f : ℝ → ℝ) : ℝ :=
  let T := A.filter (fun x => ∀ y ∈ A, f y ≤ f x)
  if h : T.Nonempty then T.min' h else 0

private theorem best_spec {A : Finset ℝ} (hA : A.Nonempty) (f : ℝ → ℝ) :
    best A f ∈ A ∧ (∀ y ∈ A, f y ≤ f (best A f)) ∧
    ∀ y ∈ A, f (best A f) ≤ f y → best A f ≤ y := by
  let T := A.filter (fun x => ∀ y ∈ A, f y ≤ f x)
  obtain ⟨x,hx,hm⟩ := Finset.exists_max_image A f hA
  have ht : T.Nonempty := ⟨x,Finset.mem_filter.mpr ⟨hx,hm⟩⟩
  have eq : best A f = T.min' ht := dite_eq_left ht
  have m := Finset.mem_filter.mp (T.min'_mem ht)
  rw [eq]
  exact ⟨m.1, m.2, fun y hy hl => T.min'_le y
    (Finset.mem_filter.mpr ⟨hy, fun z hz => (m.2 z hz).trans hl⟩)⟩

def chooseCut (U N : Finset J) (w d c e : J → ℝ) (H : ℝ) : ℝ :=
  best ((knots U N d c e H).filter fun R => 2*H ≤ R ∧ R ≤ 3*H)
    (score U N w d c e H)

private def Chord (L R T : ℝ) (f : ℝ → ℝ) : Prop :=
  (T-L)*f R ≤ (T-R)*f L + (R-L)*f T

variable {L R T H a : ℝ}

/-- An affine positive part away from the interior of its kink. -/
private theorem kink (hl : L < R) (ht : R < T)
    (ha : a/(B-V) ≤ L ∨ T ≤ a/(B-V)) :
    (T-L)*max 0 (a-R*(B-V)) =
    (T-R)*max 0 (a-L*(B-V)) + (R-L)*max 0 (a-T*(B-V)) := by
  have hp : 0 < B-V := by norm_num [B,V]
  rcases ha with hs|hs
  · have h := (div_le_iff₀ hp).mp hs
    have h' := h.trans (mul_le_mul_of_nonneg_right hl.le hp.le)
    have h'' := h'.trans (mul_le_mul_of_nonneg_right ht.le hp.le)
    rw [max_eq_left (sub_nonpos.mpr h'), max_eq_left (sub_nonpos.mpr h),
      max_eq_left (sub_nonpos.mpr h'')]
    ring
  · have h := (le_div_iff₀ hp).mp hs
    have h' := (mul_le_mul_of_nonneg_right ht.le hp.le).trans h
    have h'' := (mul_le_mul_of_nonneg_right hl.le hp.le).trans h'
    rw [max_eq_right (sub_nonneg.mpr h'), max_eq_right (sub_nonneg.mpr h''),
      max_eq_right (sub_nonneg.mpr h)]
    ring

private theorem old_floor {d : ℝ} (hd : 0 ≤ d) (H R c : ℝ) :
    W H d c + pD H d - (tD H d + (R-H) + debt H R d) ≤ oldScore H R d c := by
  unfold oldScore
  by_cases hm : mark H R d c
  · rw [ite_eq_left hm]
    have ht : d ≤ tD H d := le_max_right _ _
    have hD : 0 ≤ debt H R d := le_max_left _ _
    linarith only [ht,hD,hd,hm.2]
  · rw [ite_eq_right hm]

private theorem old_chord {d c : ℝ} (hl : L < R) (ht : R < T) (hd : 0 ≤ d)
    (hx : H+c+d ≤ L ∨ T ≤ H+c+d) (hy : B*(H+d)/(B-V) ≤ L ∨ T ≤ B*(H+d)/(B-V)) :
    Chord L R T (fun x => oldScore H x d c) := by
  unfold Chord
  dsimp only
  by_cases hm : mark H R d c
  · have hmL : mark H L d c := ⟨hm.1, by rcases hx with h|h <;> linarith only [hm.2,ht,h]⟩
    have hmT : mark H T d c := ⟨hm.1, by linarith only [hm.2,ht]⟩
    simp only [oldScore,ite_eq_left hm,ite_eq_left hmL,ite_eq_left hmT]
    exact le_of_eq (by ring)
  · have h := kink hl ht hy
    change (T-L)*debt H R d = (T-R)*debt H L d + (R-L)*debt H T d at h
    refine le_trans ?_ (add_le_add
      (mul_le_mul_of_nonneg_left (old_floor hd H L c) (sub_nonneg.mpr ht.le))
      (mul_le_mul_of_nonneg_left (old_floor hd H T c) (sub_nonneg.mpr hl.le)))
    rw [oldScore,ite_eq_right hm]
    linarith only [h]

private theorem fresh_chord {e : ℝ} (hl : L < R) (ht : R < T)
    (hy : 2*B*e/(B-V) ≤ L ∨ T ≤ 2*B*e/(B-V)) :
    Chord L R T (fun x => freshScore H x e) := by
  unfold Chord freshScore
  by_cases he : 100*e ≤ 127*H
  · simp only [ite_eq_left he, ψ]
    linarith only [kink hl ht hy]
  · simp only [ite_eq_right he, mul_zero, add_zero, le_refl]

private theorem sum_chord {U : Finset J} {w : J → ℝ} (hw : ∀ i, 0 ≤ w i)
    (f : J → ℝ → ℝ) (hf : ∀ i ∈ U, Chord L R T (f i)) :
    Chord L R T (fun x => ∑ i ∈ U, w i * f i x) := by
  unfold Chord
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have h := hf i hi
  unfold Chord at h
  linarith only [mul_le_mul_of_nonneg_left h (hw i)]

private theorem score_chord {U N : Finset J} {w d c e : J → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hd : ∀ i ∈ U, 0 ≤ d i)
    (hl : L < R) (ht : R < T) (h : ∀ z ∈ knots U N d c e H, z ≤ L ∨ T ≤ z) :
    Chord L R T (score U N w d c e H) := by
  have ho := sum_chord (U := U) hw (fun i x => oldScore H x (d i) (c i))
    (fun i hi => old_chord hl ht (hd i hi)
      (h _ (by simp only [knots, Finset.mem_insert, Finset.mem_union]
               exact .inr (.inr (.inl (.inl (Finset.mem_image_of_mem _ hi))))))
      (h _ (by simp only [knots, Finset.mem_insert, Finset.mem_union]
               exact .inr (.inr (.inl (.inr (Finset.mem_image_of_mem _ hi)))))))
  have hn := sum_chord (U := N) hw (fun i x => freshScore H x (e i))
    (fun i hi => fresh_chord hl ht
      (h _ (by simp only [knots, Finset.mem_insert, Finset.mem_union]
               exact .inr (.inr (.inr (Finset.mem_image_of_mem _ hi))))))
  unfold Chord at *
  unfold score
  linarith only [ho,hn]

private theorem best_interval {A : Finset ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≤ b)
    (hc : ∀ {L R T}, L < R → R < T → (∀ z ∈ A, z ≤ L ∨ T ≤ z) → Chord L R T f) :
    let x := best (A.filter fun y => a ≤ y ∧ y ≤ b) f
    a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x ≤ f y → f y ≤ f x ∧ x ≤ y := by
  let F := A.filter fun y => a ≤ y ∧ y ≤ b
  let x := best F f
  obtain ⟨hm,hh,ht⟩ := best_spec (A := F)
    ⟨a,Finset.mem_filter.mpr ⟨ha,le_rfl,hab⟩⟩ f
  refine ⟨(Finset.mem_filter.mp hm).2.1, (Finset.mem_filter.mp hm).2.2, ?_⟩
  intro R h₁ h₂ hR
  by_cases mem : R ∈ A
  · have hr : R ∈ F := Finset.mem_filter.mpr ⟨mem,h₁,h₂⟩
    exact ⟨hh R hr,ht R hr hR⟩
  let left := A.filter (· ≤ R)
  let right := A.filter (R ≤ ·)
  have la : a ∈ left := Finset.mem_filter.mpr ⟨ha,h₁⟩
  have rb : b ∈ right := Finset.mem_filter.mpr ⟨hb,h₂⟩
  let L := left.max' ⟨a,la⟩
  let T := right.min' ⟨b,rb⟩
  have hl : L ∈ A ∧ L ≤ R := Finset.mem_filter.mp (left.max'_mem _)
  have hT : T ∈ A ∧ R ≤ T := Finset.mem_filter.mp (right.min'_mem _)
  have hL : L < R := lt_of_le_of_ne hl.2 (fun e => mem (e ▸ hl.1 : R ∈ A))
  have hU : R < T := lt_of_le_of_ne hT.2 (fun e => mem (e.symm ▸ hT.1 : R ∈ A))
  have hlF : L ∈ F := Finset.mem_filter.mpr ⟨hl.1,left.le_max' a la,hl.2.trans h₂⟩
  have htF : T ∈ F := Finset.mem_filter.mpr ⟨hT.1,h₁.trans hT.2,right.min'_le b rb⟩
  have h := hc hL hU (fun z hz =>
    (le_total z R).imp (fun h => left.le_max' z (Finset.mem_filter.mpr ⟨hz,h⟩))
      (fun h => right.min'_le z (Finset.mem_filter.mpr ⟨hz,h⟩)))
  unfold Chord at h
  have eq : f R ≤ f L := by
    by_contra! he
    have hl' := mul_lt_mul_of_pos_left he (sub_pos.mpr hU)
    have ht' := mul_le_mul_of_nonneg_left ((hh T htF).trans hR) (sub_nonneg.mpr hl.2)
    linarith only [h,hl',ht']
  exact ⟨eq.trans (hh L hlF), (ht L hlF (hR.trans eq)).trans hl.2⟩

theorem chooseCut_spec {U N : Finset J} {w d c e : J → ℝ}
    (hH : 0 ≤ H) (hw : ∀ i, 0 ≤ w i) (hd : ∀ i ∈ U, 0 ≤ d i) :
    let x := chooseCut U N w d c e H
    let f := score U N w d c e H
    2*H ≤ x ∧ x ≤ 3*H ∧ (∀ R, 2*H ≤ R → R ≤ 3*H → f R ≤ f x) ∧
      ∀ R, 2*H ≤ R → R ≤ 3*H → f x ≤ f R → x ≤ R := by
  have h := best_interval (A := knots U N d c e H)
    (a := 2*H) (b := 3*H) (f := score U N w d c e H)
    (by simp [knots]) (by simp [knots]) (by linarith only [hH])
    (fun hl ht => score_chord hw hd hl ht)
  exact ⟨h.1,h.2.1,fun R hr hr' => le_of_not_gt
    (fun hgt => hgt.not_ge (h.2.2 R hr hr' hgt.le).1),
    fun R hr hr' hs => (h.2.2 R hr hr' hs).2⟩

theorem chooseCut_congr {U N : Finset J} {w d c e w' d' c' e' : J → ℝ}
    (hw : ∀ i ∈ U, w i = w' i) (hwN : ∀ i ∈ N, w i = w' i)
    (hd : ∀ i ∈ U, d i = d' i) (hc : ∀ i ∈ U, c i = c' i)
    (he : ∀ i ∈ N, e i = e' i) :
    chooseCut U N w d c e H = chooseCut U N w' d' c' e' H := by
  have hk : knots U N d c e H = knots U N d' c' e' H := by
    have hA : U.image (fun i => H+c i+d i) = U.image (fun i => H+c' i+d' i) :=
      Finset.image_congr (by intro i hi; dsimp only; rw [hd i hi,hc i hi])
    have hB : U.image (fun i => B*(H+d i)/(B-V)) =
        U.image (fun i => B*(H+d' i)/(B-V)) :=
      Finset.image_congr (by intro i hi; dsimp only; rw [hd i hi])
    have hC : N.image (fun i => 2*B*e i/(B-V)) = N.image (fun i => 2*B*e' i/(B-V)) :=
      Finset.image_congr (by intro i hi; dsimp only; rw [he i hi])
    rw [knots,knots,hA,hB,hC]
  have hf : score U N w d c e H = score U N w' d' c' e' H := by
    funext x
    unfold score
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl (by intro i hi; rw [hd i hi,hc i hi,hw i hi]))
      (Finset.sum_congr rfl (by intro i hi; rw [he i hi,hwN i hi]))
  rw [chooseCut,chooseCut,hk,hf]

end OnlineTRP
