import ClockSpectra.EqualAffineSupport

/-! A true relation of area 16m. On the zero side the sections have
disjoint supports. On the one side the second entry is trivial. -/
namespace ClockSpectra.EqualAffine.Relation
open Same Word

def A (P : Rules) := up P (ad h (F P))
def G (P : Rules) := comm (A P) (C P)
def Flips (P : Rules) (w : Word) (b : Bool) := ∀ p, ev P w p 0 = (p 0 ^^ b)

variable {P : Rules} {u v : Word} {b : Bool}

theorem flip_h (d : Inverse P) : Flips P h true := by
  intro p
  obtain ⟨a,q,rfl⟩ := split_input p
  have hd : digit (-delta P) = true := by have := d.odd;simp [digit];omega
  rw [ev,prod,d.normal,T_step,hd,Bool.xor_false];rfl

theorem root (d : Inverse P) (w : Word) : ∃ b, Flips P w b := by
  induction w with
  | h => exact ⟨true,flip_h d⟩
  | hi =>
    refine ⟨true,fun p => ?_⟩
    have he := flip_h d (ev P (rev h) p)
    rw [act_cancel' d] at he
    change ev P (rev h) p 0 = _
    rw [he];simp
  | t i => exact ⟨digit i,fun _ => rfl⟩
  | cat u v ih jh =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := jh
    refine ⟨a ^^ b,fun p => ?_⟩
    change ev P v (ev P u p) 0 = _
    rw [hb,ha,Bool.xor_assoc]

theorem fixes_conj (d : Inverse P) (hu : Flips P u true) (hv : fixes P v false) :
    fixes P (ad u v) true := by
  intro p
  obtain ⟨a,q,he⟩ := split_input (ev P u (prepend true p))
  have ha : a = false := (congrFun he 0).symm.trans (hu _)
  subst a
  simp only [ad,ev_cat,prod]
  rw [he,hv,← he,act_cancel d]

theorem preserves (d : Inverse P) (hv : fixes P v b) (p : Mask) :
    ∃ q, ev P v (prepend (!b) p) = prepend (!b) q := by
  obtain ⟨a,q,he⟩ := split_input (ev P v (prepend (!b) p))
  by_cases e : a = b
  · subst a
    have hh := congrArg (ev P (rev v)) (he.trans (hv q).symm)
    rw [act_cancel d,act_cancel d] at hh
    have := (prepend_eq hh).1
    cases b <;> contradiction
  · have ha : a = !b := by cases a <;> cases b <;> simp_all
    exact ⟨q,by rw [he,ha]⟩

theorem disjoint (d : Inverse P) (hu : fixes P u true) (hv : fixes P v false) :
    ev P u ⋆ ev P v = ev P v ⋆ ev P u := by
  funext p
  obtain ⟨a,q,rfl⟩ := split_input p
  unfold prod
  cases a
  · obtain ⟨r,hr⟩ := preserves d hu q
    simp only [Bool.not_true] at hr
    rw [hv,hr,hv]
  · obtain ⟨r,hr⟩ := preserves d hv q
    simp only [Bool.not_false] at hr
    rw [hu,hr,hu]

theorem C_high (d : Inverse P) : fixes P (C P) true := by
  intro p
  simp only [C,ad,ev_cat,prod]
  rw [B_one d]
  obtain ⟨a,q,he⟩ := split_input (ev P (up P (swap P)) (prepend true p))
  have ha : a = true := (congrFun he 0).symm.trans (fixed_side d _ _)
  subst a
  rw [he,B_one d,← he,act_cancel d]

private theorem meet_aux (f g f' g' : Act)
    (hf : ∀ p, f (prepend false p) = prepend false (f' p))
    (hg : ∀ p, g (prepend false p) = prepend false (g' p))
    (hf' : ∀ p, f (prepend true p) 0 = true)
    (hg' : ∀ p, g (prepend true p) = prepend true p)
    (hc : f' ⋆ g' = g' ⋆ f') : f ⋆ g = g ⋆ f := by
  funext p
  obtain ⟨a,q,rfl⟩ := split_input p
  unfold prod
  cases a
  · rw [hf,hg,hg,hf]
    exact congrArg (prepend false) (congrFun hc q)
  · obtain ⟨a,r,he⟩ := split_input (f (prepend true q))
    have ha : a = true := (congrFun he 0).symm.trans (hf' _)
    subst a
    rw [hg',he,hg']

theorem meet (d : Inverse P) (w : Word) (hu : fixes P w true) (hk : period P%2 = 0) :
    ev P (up P w) ⋆ ev P (C P) = ev P (C P) ⋆ ev P (up P w) :=
  meet_aux _ _ _ _ (lifted d w) (C_low d) (fixed_side d w) (C_high d)
    (disjoint d hu (Y_zero d hk))

theorem G_true (d : Inverse P) (hk : period P%2 = 0) : ev P (G P) = id :=
  true_comm d (meet d _ (fixes_conj d (flip_h d) (F_zero d)) hk)

theorem G_area (P : Rules) : area (G P) = 16*delta P := by
  unfold G
  rw [area_comm]
  simp only [A,C,B,F,swap,x_up,y_up,x_cat,y_cat,x_ad,y_ad,x,y]
  grind

theorem two_copies (d : Inverse P) (hk : period P%2 = 0) (u : Word)
    (he : image d (G P) * conj (image d u) (image d (G P)) = 1) :
    ∃ l : Int, Signed P id l ∧ l ∣ 32*delta P*(1+offset P true) := by
  let v := G P * ad u (G P)
  have hv : image d v = 1 := he
  have h₀ : ev P v = id := by
    simp only [v,ad,ev_cat,G_true d hk,Same.right_id,cancel d]
  have h₁ : area v = 32*delta P := by
    have hx : x (G P) = 0 := x_comm ..
    have hy : y (G P) = 0 := y_comm ..
    simp [v,hx,hy,G_area];omega
  obtain ⟨_,_,z,lo,hi,ha⟩ := (same (v := 1)).mp hv
  have hz : ev P z = id := by
    funext p
    obtain ⟨a,q,rfl⟩ := split_input p
    cases a
    · simpa only [ev_one,h₀,id_eq] using lo q
    · exact hi q
  refine ⟨size P z,by rw [← hz];exact signed d z,-period P,?_⟩
  change period P * size P z = (0-area v)*(1+offset P true) at ha
  rw [h₁] at ha
  grind

end ClockSpectra.EqualAffine.Relation
