import ClockSpectra.EqualAffineOrbit

/-! When the period divides twice the length difference, conjugation
reverses four consecutive terms of the orbit. Two copies of the area
relation cancel in the quotient and give a positive pulse. -/
namespace ClockSpectra.EqualAffine.Relation
open Word
variable {P : Rules}

theorem double_center (d : Inverse P) : centerQ (Tq d (2*period P)) :=
  central_mul d ⟨2,Int.mul_comm ..⟩

theorem image_A (d : Inverse P) : image d (A P) = rotation d * rotation d := by
  rw [A,up_ad,image_ad]
  change conj (rotation d)
    (rotation d * Tq d (2*period P) * (rotation d * Tq d (2*period P)) *
      Tq d (2*(-2*period P))) = _
  rw [show 2*(-2*period P) = -2*(2*period P) by omega,square_shift _ _ (double_center d),
    conj_mul,conj_self]

theorem image_C (d : Inverse P) : image d (C P) = E d * conj (rotation d) (E d) := by
  rw [C,image_cat,image_ad,image_B]
  change E d * conj (rotation d * Tq d (2*period P)) (E d) = _
  rw [conj_cat,double_center d]

theorem image_G (d : Inverse P) : image d (G P) =
    conj (rotation d) (conj (rotation d) (image d (C P))) * inv (image d (C P)) := by
  rw [G,comm,image_cat,image_inv,image_ad,image_A,conj_cat]

theorem mirror (d : Inverse P) (hk : period P ∣ 2*delta P) (a : Q d) :
    conj (H d) (conj (rotation d) (conj a (E d))) =
      conj (inv (rotation d)) (conj (H d) (conj a (E d))) := by
  have he : H d * rotation d =
      E d * Tq d (-(2*delta P)) * inv (rotation d) * H d := by
    change H d * (H d * Tq d (-delta P)) =
      (H d * H d) * Tq d (-(2*delta P)) * inv (H d * Tq d (-delta P)) * H d
    simp only [inv_cat,tq_inv,m_assoc,cancel_left,one_right,tq_add]
    rw [show -(2*delta P)+ - -delta P= -delta P by omega]
  rw [← conj_cat,he,conj_cat,conj_cat,conj_cat,central_mul d (Int.dvd_neg.mpr hk)]
  rw [← conj_cat (H d) a,← conj_cat (inv (rotation d)),orbit_comm]

def turn (P : Rules) := J P * (J P * (J P * h))

theorem reverse_four (d : Inverse P) (hk : period P ∣ 2*delta P) :
    image d (G P) * conj (image d (turn P)) (image d (G P)) = 1 := by
  let r := rotation d
  let e := E d
  let s := image d (turn P)
  let c := image d (C P)
  have h₀ : conj s e = conj r (conj r (conj r e)) := by
    change conj (r*(r*(r*H d))) (E d) = _
    rw [conj_cat,conj_cat,conj_cat,H_fixes]
  have hs (a : Q d) :
      conj s (conj r (conj a e)) = conj (inv r) (conj s (conj a e)) := by
    change conj (r*(r*(r*H d))) (conj r (conj a (E d))) =
      conj (inv r) (conj (r*(r*(r*H d))) (conj a (E d)))
    simp only [conj_cat,unact]
    rw [show r = rotation d from rfl,mirror d hk,act_inv]
  have h₁ : conj s (conj r e) = conj r (conj r e) := by
    have he := hs 1
    rw [conj_one,h₀,unact] at he;exact he
  have h₂ : conj s (conj r (conj r e)) = conj r e := by rw [hs,h₁,unact]
  have h₃ : conj s (conj r (conj r (conj r e))) = e := by
    have he := hs (r*r)
    rw [conj_cat r r,h₂,unact] at he;exact he
  have hc : c = e * conj r e := image_C d
  have hc' : c = conj r e * e := hc.trans (commutes.mp (orbit_comm d r))
  have hv : conj s c = conj r (conj r c) := by
    calc
      _ = conj r (conj r (conj r e)) * conj r (conj r e) := by rw [hc,conj_mul,h₀,h₁]
      _ = _ := by rw [hc',conj_mul,conj_mul]
  have hw : conj s (conj r (conj r c)) = c := by
    rw [hc,conj_mul r,conj_mul r,conj_mul s,h₂,h₃]
    exact hc'.symm.trans hc
  rw [image_G d]
  change (conj r (conj r c) * inv c) * conj s (conj r (conj r c) * inv c) = _
  rw [conj_mul,conj_inv,hw,hv,m_assoc,left_cancel,cancel_right]

theorem special {n : Nat} (hn : Level P n) (hk : K P = 0) (hc : common P = 1)
    (hd : period P ∣ 2*delta P) : HasClass P .II := by
  let d : Inverse P := ⟨hn.toLayout,hk,hn.diff⟩
  have he : period P%2 = 0 := by
    have hp := (d.params d.vanish).2
    have ha := hn.den
    have hb := hn.diff
    unfold K at hk
    omega
  obtain ⟨_,hl,hh⟩ := two_copies d he (turn P) (reverse_four d hd)
  exact hn.from_signed hk hc hl hh

end ClockSpectra.EqualAffine.Relation
