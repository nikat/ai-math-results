import ClockSpectra.TraceLattice
import ClockSpectra.BinaryErase
import ClockSpectra.Interleaving

/-!
# Realizing the count model on arbitrary mixed critical productions

Both sections of an identity are identities. The proof carries only
three counts for each product and local information about the stripes
of the productive letters. All copying gaps remain arbitrary.
-/
namespace ClockSpectra.Trace
abbrev Rules := Table (Fin 3)
abbrev Word := List (Fin 3)

structure Pattern (P : Rules) (a b : Nat) : Prop where
  copy : P 2 = [2]
  aa : (P 0).count 0 = 1
  ab : (P 0).count 1 = a
  ba : (P 1).count 0 = b
  bb : (P 1).count 1 = 0
  pos : 0 < b

def witnessed (P : Rules) (f : Word → Prop) : Family := fun k l m => ∃ w : Word,
  w.count 0 = k ∧ w.count 1 = l ∧ w.length = m ∧ f (w.flatMap P)

def identities (P : Rules) : Family := witnessed P (fun w => Realizes P w zero)

def extraA (P : Rules) := (P 0).length - 1
def extraB (P : Rules) := (P 1).length - 1

def StripeLaw (P : Rules) (s : Side) : Prop :=
  ∀ (i : Fin 3) (x : Bool), s ([i].count 0) ([i].count 1)
    ((stripe x (P i)).count 0) ((stripe x (P i)).count 1)

def Additive (s : Side) : Prop :=
  s 0 0 0 0 ∧ ∀ a b i j c d k l, s a b i j → s c d k l →
    s (a+c) (b+d) (i+k) (j+l)

variable {P : Rules} {a b : Nat} {s : Side}

theorem length_counts (w : Word) :
    w.length = w.count 0 + w.count 1 + w.count 2 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.count_cons,List.length_cons]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> simp <;> omega

theorem Pattern.left_extra (h : Pattern P a b) : extraA P = a + (P 0).count 2 := by
  have he := length_counts (P 0)
  rw [h.aa,h.ab] at he
  unfold extraA
  omega

theorem Pattern.right_extra (h : Pattern P a b) :
    extraB P = b-1 + (P 1).count 2 := by
  have he := length_counts (P 1)
  rw [h.ba,h.bb] at he
  have := h.pos
  unfold extraB
  omega

theorem expansions (h : Pattern P a b) (w : Word) :
    (w.flatMap P).count 0 = w.count 0 + b * w.count 1 ∧
    (w.flatMap P).count 1 = a * w.count 0 ∧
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
    have := h.pos
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp [-List.length_flatMap,h.copy,h.aa,h.ab,h.ba,h.bb] <;> omega

theorem stripe_append (x : Bool) (u v : Word) :
    stripe x (u ++ v) = stripe x u ++ stripe (x ^^ parity u) v := by
  induction u generalizing x with
  | nil => simp [stripe]
  | cons i u ih => cases x <;> simp [stripe,ih]

theorem product_law (hs : StripeLaw P s) (ha : Additive s) (w : Word) (x : Bool) :
    s (w.count 0) (w.count 1)
      ((stripe x (w.flatMap P)).count 0) ((stripe x (w.flatMap P)).count 1) := by
  induction w generalizing x with
  | nil => exact ha.1
  | cons i w ih =>
    rw [List.flatMap_cons,stripe_append,List.count_append,List.count_append]
    have he (j : Fin 3) : (i::w).count j = [i].count j + w.count j := by
      rw [List.count_cons,List.count_cons,List.count_nil]; omega
    rw [he,he]
    exact ha.2 _ _ _ _ _ _ _ _ (hs i x) (ih _)

theorem witness_layer (h : Pattern P a b) (hs : StripeLaw P s) (ha : Additive s)
    {f g : Word → Prop} (fix : ∀ w, f w → parity w = false ∧ ∀ x, g (sweep P x w)) :
    Layer (witnessed P f) (witnessed P g) a b (extraA P) (extraB P) s := by
  rintro _ _ _ ⟨w,rfl,rfl,rfl,hw⟩
  let r := w.flatMap P
  let u := stripe false r
  let v := stripe true r
  obtain ⟨h0,hchild⟩ := fix r hw
  simp only [sweep_stripe] at hchild
  have hlen : v.length = u.length ∧ 2*u.length = r.length := by
    unfold u v
    have h' := stripe_lengths r
    simp [parity] at h0
    omega
  obtain ⟨he,hf,hg⟩ := expansions h w
  exact ⟨_,_,_,_,u.length,⟨u,rfl,rfl,rfl,hchild false⟩,⟨v,rfl,rfl,hlen.1,hchild true⟩,
    (Binary.count_stripe 0 r).trans he,(Binary.count_stripe 1 r).trans hf,
    hlen.2.trans hg,product_law hs ha w false,product_law hs ha w true⟩


theorem identity_steps (h : Pattern P a b) (hs : StripeLaw P s) (ha : Additive s) :
    Steps (identities P) a b (extraA P) (extraB P) s := by
  exact witness_layer h hs ha (fun _ hw => (realizes_iff.mp hw))

private theorem copied {s : Side} (h : Pattern P a b) (hs : s 0 0 0 0) (x : Bool) :
    s ([(2 : Fin 3)].count 0) ([(2 : Fin 3)].count 1)
      ((stripe x (P 2)).count 0) ((stripe x (P 2)).count 1) := by
  rw [h.copy]
  cases x <;> exact hs

theorem first_laws (h : Pattern P 1 2) :
    StripeLaw P splitA ∨ StripeLaw P joinedA ∨ ∃ σ, StripeLaw P (pairedA σ) := by
  let x := (stripe false (P 0)).count 0
  let y := (stripe false (P 0)).count 1
  let r := (stripe false (P 1)).count 0
  have ha := Binary.count_stripe 0 (P 0)
  have hb := Binary.count_stripe 1 (P 0)
  have hc := Binary.count_stripe 0 (P 1)
  have hd := Binary.count_stripe 1 (P 1)
  rw [h.aa] at ha
  rw [h.ab] at hb
  rw [h.ba] at hc
  rw [h.bb] at hd
  by_cases hr : r = 1
  · by_cases hs : x + y = 1
    · left
      intro i t
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · change (stripe t (P 0)).count 0 + (stripe t (P 0)).count 1 = 1
        cases t <;> omega
      · change (stripe t (P 1)).count 0 + (stripe t (P 1)).count 1 = 1
        cases t <;> omega
      · exact copied h (s := splitA) rfl t
    · right; left
      intro i t
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
      · change (stripe t (P 0)).count 0 = (stripe t (P 0)).count 1 + 0
        cases t <;> omega
      · change (stripe t (P 1)).count 0 = (stripe t (P 1)).count 1 + 1
        cases t <;> omega
      · exact copied h (s := joinedA) rfl t
  · right;right
    refine ⟨decide (x+y = 1),?_⟩
    intro i t
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · change ((stripe t (P 0)).count 0 + (stripe t (P 0)).count 1)%2 =
        (if decide (x+y = 1) then 1 else 0)
      simp only [decide_eq_true_eq]
      cases t <;> split <;> omega
    · change ((stripe t (P 1)).count 0 + (stripe t (P 1)).count 1)%2 =
        (if decide (x+y = 1) then 0 else 0)
      cases t <;> split <;> omega
    · exact copied h (s := pairedA _) (by simp [pairedA]) t

theorem second_laws (h : Pattern P 2 1) : StripeLaw P splitB ∨ StripeLaw P pairedB := by
  have ha := Binary.count_stripe 1 (P 0)
  have hb := Binary.count_stripe 1 (P 1)
  rw [h.ab] at ha
  rw [h.bb] at hb
  by_cases hx : (stripe false (P 0)).count 1 = 1
  · left
    intro i t
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · change (stripe t (P 0)).count 1 = 1
      cases t <;> omega
    · change (stripe t (P 1)).count 1 = 0
      cases t <;> omega
    · exact copied h (s := splitB) rfl t
  · right
    intro i t
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl
    · change (stripe t (P 0)).count 1 % 2 = 0
      cases t <;> omega
    · change (stripe t (P 1)).count 1 % 2 = 0
      cases t <;> omega
    · exact copied h (s := pairedB) rfl t

end ClockSpectra.Trace
