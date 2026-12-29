import ClockSpectra.RadixGeneralSplit
import ClockSpectra.RadixGeneralZero

/-!
# A critical singleton above the radix pair

The lower rules are fixed. The upper rule can have arbitrary length and
arbitrary placement of its two upper letters. We exclude a pulse by
separate arguments for opposite stripes and a common stripe.
-/
namespace ClockSpectra.RadixGeneral
open Profile
variable {P : Rules}

theorem split_two (w : W) (hw : w.count 0 = 2) :
    ∃ l m u : W, w=l++[0]++m++[0]++u ∧ 0 ∉ l ∧ 0 ∉ m ∧ 0 ∉ u := by
  obtain ⟨i,j,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (show 0<w.count 0 by omega))
  simp [List.count_append] at hw
  by_cases hi : i.count 0 = 1
  · obtain ⟨l,m,rfl,hl,hm⟩ := split_one _ hi
    refine ⟨l,m,j,by simp,hl,hm,?_⟩
    intro hj
    have := List.count_pos_iff.mpr hj
    omega
  · obtain ⟨m,u,rfl,hm,hu⟩ := split_one j (by omega)
    refine ⟨i,m,u,by simp,?_,hm,hu⟩
    intro h
    have := List.count_pos_iff.mpr h
    omega

theorem same_class (h : Shape P) (z : Bool) (hz : (stripe z (P 0)).count 0=2) :
    HasClass P .I := by
  have hv : 0 ∉ stripe (!z) (P 0) := by
    intro he
    have hh := List.count_pos_iff.mpr he
    have hc := Binary.count_stripe 0 (P 0)
    rw [h.copies] at hc
    cases z <;> simp only [Bool.not_true,Bool.not_false] at hh <;> omega
  obtain ⟨l,m,u,hm,hl,hm',hu⟩ := split_two _ hz
  have hs : Same P z l m u (stripe (!z) (P 0)) := ⟨h,hl,hm',hu,hv,hm,rfl⟩
  by_cases hd : low m-leftEnd z l-rightEnd (z ^^ parity (P 0)) u = 0
  · apply hs.zero_class
    have ha := congrArg D.a hd
    have hb := congrArg D.b hd
    simp at ha hb
    apply D.ext <;> simp <;> omega
  · exact hs.nonzero hd

theorem Shape.classI (h : Shape P) : HasClass P .I := by
  have hc := Binary.count_stripe 0 (P 0)
  rw [h.copies] at hc
  by_cases hs : (stripe true (P 0)).count 0=1
  · exact split_class h hs
  by_cases ht : (stripe true (P 0)).count 0=2
  · exact same_class h true ht
  · exact same_class h false (by omega)

def check (P : Rules) : Bool :=
  decide ((P 0).count 0=2 ∧ 2<(P 0).length ∧ P 1=[2] ∧ P 2=[1,1])

theorem check_complete (h : Shape P) : check P=true :=
  decide_eq_true ⟨h.copies,h.pos,h.left,h.right⟩

theorem check_iff : check P=true ↔ Shape P := by
  constructor
  · intro h
    obtain ⟨h₀,hp,h₁,h₂⟩ := of_decide_eq_true h
    exact ⟨h₀,hp,h₁,h₂⟩
  · exact check_complete

theorem check_sound (h : check P=true) : HasClass P .I := (check_iff.mp h).classI

end ClockSpectra.RadixGeneral
