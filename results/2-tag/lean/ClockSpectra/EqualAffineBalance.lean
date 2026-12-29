import ClockSpectra.EqualAffineLift

/-! Balanced counts and lengths for all identity words. The signed
sums are scaled by the odd length difference and the ordinary sums by
the gap error, so the sibling relation involves only integers. -/
namespace ClockSpectra.EqualAffine

def good (P : Rules) (w : W) := IdWord P w ∧ arity w % 4 = 2
def center (w : W) : Int := (w.count 2:Int) - ((arity w/2:Nat):Int)
def drift (P : Rules) (w : W) : Int :=
  (w.length:Int) - ((arity w/2:Nat):Int)*(offset P false + offset P true + 2)
def digitA (P : Rules) (w : W) := err P * delta P * center (sec P w false)
def digitB (P : Rules) (w : W) :=
  delta P * (err P * gray P w false - K P * signB (sec P w false))
def resA (P : Rules) (w : W) := err P * drift P (sec P w false)
def resB (P : Rules) (w : W) := delta P * alt (weight P) w

variable {P : Rules} {n : Nat} {w : W}

theorem Layout.stable (h : Layout P) : Closed P (good P) := by
  intro w hw x
  exact ⟨sec_id hw.1 x,by rw [h.sec_arity];exact hw.2⟩

theorem Level.odd_good (h : Level P n) (hw : IdWord P w) (ho : w.length%2 = 1) :
    good P w := ⟨hw,by rw [h.balance hw,← h.length_parity hw,ho]⟩

theorem Layout.drift_step (h : Layout P) (hw : good P w) (x : Bool) :
    drift P w = delta P * center w + 2*drift P (sec P w x) := by
  have he : 2*((sec P w x).length:Int) =
      w.length + (1+offset P false)*arity w - delta P*(w.count 2 : Int) :=
    h.child_length hw.1 _
  have ha : (arity w:Int) = 2*((arity w/2:Nat):Int) := by have := hw.2;omega
  unfold drift center
  rw [h.sec_arity]
  unfold delta at *
  grind

theorem Layout.center_pair (h : Layout P) (hw : good P w) :
    center (sec P w true) = -center (sec P w false) := by
  have he : (sec P w true).count 2 + (sec P w false).count 2 = arity w :=
    (Binary.count_stripe 2 (w.flatMap P)).trans (h.count_second w)
  have := hw.2
  unfold center
  rw [h.sec_arity,h.sec_arity]
  omega

theorem Layout.ordinary (h : Layout P) : Digit P (good P) (digitA P) (resA P) := by
  constructor
  · intro w hw
    have := h.drift_step (h.stable w hw false) false
    unfold digitA resA
    grind
  · intro w hw
    have hl : drift P (sec P w false) = drift P (sec P w true) := by
      have := h.drift_step hw false
      have := h.drift_step hw true
      omega
    have := h.drift_step (h.stable w hw true) false
    have := h.center_pair hw
    unfold digitA resA
    grind

theorem Layout.signed (h : Layout P) : Digit P (good P) (digitB P) (resB P) := by
  have step (w : W) (hw : good P w) (x : Bool) :
      alt (weight P) w = err P * gray P w x - K P * signB (sec P w x) +
        2*alt (weight P) (sec P w x) ∧
      (-1:Int)^arity w = 1 := by
    have hu := h.alternating w x
    have hp : parity (w.flatMap P) = false := hw.1.2 []
    have hq : (-1:Int)^arity w = 1 := by
      have := hw.2
      rw [show arity w = 2*(arity w/2) by omega,Int.pow_mul,
        show (-1:Int)^2 = 1 by decide,Int.one_pow]
    rw [hq,out,hp,Bool.xor_false] at hu
    exact ⟨by omega,hq⟩
  constructor
  · intro w hw
    have := (step w hw false).1
    unfold digitB resB;grind
  · intro w hw
    obtain ⟨he,hq⟩ := step w hw true
    have hv := h.pair w
    rw [hq] at hv
    have hl : signB (sec P w false) = -signB (sec P w true) := by omega
    have hg : gray P w false = -gray P w true := by omega
    unfold digitB resB;grind

theorem Level.siblings (h : Level P n) (hp : Singleton.nonzero P) :
    Siblings P (good P) (digitA P) (digitB P) (delta P*K P) := by
  intro w hw x
  have hv := h.stable _ (h.stable _ hw x) false
  have hh := h.balance hv.1
  obtain ⟨b,hb⟩ := h.sibling (h.four hp) w (by have := hw.2;omega) x
  refine ⟨b,signB (sec P (sec P w x) false),?_,?_⟩
  · rw [signB_parity]
    have := hv.2;omega
  · unfold digitA digitB center
    rw [h.sec_arity,h.sec_arity,hb]
    grind

theorem Level.zeros (h : Level P n) (hp : Singleton.nonzero P) :
    K P = 0 ∧ ∀ w, Lower P (good P) w → drift P (sec P w false) = 0 := by
  obtain ⟨u,hu,ho⟩ := odd_identity hp
  have hex : ∃ w, good P w := ⟨u,h.odd_good hu ho⟩
  have hd : delta P ≠ 0 := by have := h.diff;omega
  have he : err P ≠ 0 := by
    obtain ⟨k,hk⟩ := h.first
    rw [hk]
    exact Int.mul_ne_zero (Int.pow_ne_zero (by decide)) (by omega)
  obtain ⟨hk,ha⟩ := lift_zero h.stable hex h.ordinary h.signed (h.siblings hp)
  refine ⟨(Int.mul_eq_zero.mp hk).resolve_left hd,?_⟩
  intro w hw
  have hz : resA P w = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (h.ordinary.residual h.stable (resA P w).natAbs
        (fun v hv => by rw [ha _ hv];simp) w hw)
    rw [Int.natAbs_pow];exact Nat.lt_two_pow_self
  exact (Int.mul_eq_zero.mp hz).resolve_left he

theorem Level.drift_zero (h : Level P n) (hp : Singleton.nonzero P)
    (hw : good P w) : drift P (sec P w false) = 0 := by
  have hz := (h.zeros hp).2
  have hl := h.drift_step (h.stable _ hw false) false
  have hr := h.drift_step (h.stable _ hw true) false
  rw [hz _ (below hw P false)] at hl
  rw [hz _ (below hw P true),h.center_pair hw] at hr
  have := h.drift_step hw false
  have := h.drift_step hw true
  rw [Int.mul_neg] at hr
  omega

def cost (P : Rules) (w : W) : Int :=
  (1+offset P true)*w.count 1 + (1+offset P false)*w.count 2

theorem Level.odd_cost (h : Level P n) (hp : Singleton.nonzero P)
    (hw : IdWord P w) (ho : w.length%2 = 1) : (w.length:Int) = cost P w := by
  have hv := h.odd_good hw ho
  have ht : (arity w:Int) = 2*((arity w/2:Nat):Int) := by have := hv.2;omega
  have hc : (arity w:Int) = (w.count 1:Int) + w.count 2 := by simp [arity]
  have hd := h.drift_step hv false
  rw [h.drift_zero hp hv] at hd
  unfold drift center delta at hd
  unfold cost
  grind

theorem Level.length_formula (h : Level P n) (hp : Singleton.nonzero P)
    (hw : IdWord P w) : (w.length:Int) = cost P w := by
  by_cases ho : w.length%2 = 1
  · exact h.odd_cost hp hw ho
  obtain ⟨u,hu,hu'⟩ := odd_identity hp
  have he : IdWord P (w++u) := by
    unfold IdWord;rw [List.flatMap_append]; exact realizes_add hw hu
  have hv := h.odd_cost hp he (by rw [List.length_append];omega)
  have hl := h.odd_cost hp hu hu'
  simp only [cost,List.length_append,List.count_append,Int.natCast_add] at hv hl ⊢
  grind

def common (P : Rules) :=
  Nat.gcd (1+offset P false).natAbs (1+offset P true).natAbs

theorem Level.gcd (h : Level P n) (hp : Singleton.nonzero P) : common P = 1 := by
  apply Nat.eq_one_of_dvd_one
  apply ((nonzero_iff_gcd_one P).mp hp).2
  rintro _ ⟨w,rfl,hw⟩
  apply Int.ofNat_dvd.mp
  rw [h.length_formula hp hw,cost]
  have h₁ : (common P:Int) ∣ 1+offset P true := by
    rw [← Int.dvd_natAbs,Int.ofNat_dvd];exact Nat.gcd_dvd_right _ _
  have h₂ : (common P:Int) ∣ 1+offset P false := by
    rw [← Int.dvd_natAbs,Int.ofNat_dvd];exact Nat.gcd_dvd_left _ _
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left h₁) (Int.dvd_mul_of_dvd_left h₂)

end ClockSpectra.EqualAffine
