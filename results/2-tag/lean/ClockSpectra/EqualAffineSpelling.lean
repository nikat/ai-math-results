import ClockSpectra.EqualAffineNormalize

/-! Signed lengths and conversion to positive tokens modulo the
length of the identity containing all three letters. -/
namespace ClockSpectra.EqualAffine
open Same Opposite AffineThree

def circumference (P : Rules) := bridge P false + bridge P true + 2
def Signed (P : Rules) (f : Act) (l : Int) : Prop :=
  ∃ w : W, op P true (w.flatMap P) = f ∧ (circumference P:Int) ∣ (w.length:Int)-l

variable {P : Rules} {n : Nat} {f g : Act} {l j : Int}

theorem Signed.mul (hf : Signed P f l) (hg : Signed P g j) : Signed P (f ⋆ g) (l+j) := by
  obtain ⟨u,hu,he⟩ := hf
  obtain ⟨v,hv,hj⟩ := hg
  refine ⟨u++v,by rw [List.flatMap_append,op_append,hu,hv],?_⟩
  rw [List.length_append,Int.natCast_add,
    show (u.length:Int)+v.length-(l+j) = ((u.length:Int)-l)+((v.length:Int)-j) by omega]
  exact Int.dvd_add he hj

theorem Signed.letter (P : Rules) (i : L) : Signed P (act P i) 1 :=
  ⟨[i],by simp [act],by simp⟩

theorem Signed.unit (P : Rules) : Signed P id 0 := ⟨[],by simp,by simp⟩

theorem Layout.duration (h : Layout P) (hk : K P = 0) :
    (circumference P:Int) = offset P false + offset P true + 2 := by
  have he := h.bridge_sum hk false
  simp at he;unfold circumference;omega

theorem Layout.neg_one (h : Layout P) (hk : K P = 0) (ho : delta P%2 = 1) :
    Signed P (T (-1)) (-1) := by
  obtain ⟨r,hr⟩ : ∃ r, bridge P (!r) ≠ 0 := by
    have he := h.bridge_sum hk false
    simp at he
    unfold delta at ho
    by_cases ht : bridge P true = 0
    · exact ⟨true,by simp;omega⟩
    · exact ⟨false,ht⟩
  let u := bridge P (!r)-1
  let w := pairWord P r 0 u
  have hp : Paired P (w++[0]) := by
    refine ⟨r,0,u+1,?_,by unfold u;omega⟩
    simp only [w,pairWord,← show copies u ++ [0] = copies (u+1) from copies_add u 1,
      List.append_assoc,List.cons_append]
  have he := Singleton.identity_op (h.pair_id hk hp)
  rw [List.flatMap_append,op_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    show op P true (P 0) = T 1 from h.machine] at he
  refine ⟨w,?_,?_⟩
  · have hv := congrArg (fun a => a ⋆ T (-1)) he
    simp [Same.assoc] at hv
    exact hv
  · have hc := (h.pair_length hk hp).2
    have hd := h.duration hk
    rw [List.length_append,List.length_cons,List.length_nil] at hc
    exact ⟨1,by omega⟩

theorem Layout.signed_T (h : Layout P) (hk : K P = 0) (ho : delta P%2 = 1) (l : Int) :
    Signed P (T l) l := by
  have aux (i : Int) (hi : Signed P (T i) i) (n : Nat) : Signed P (T (n*i)) (n*i) := by
    induction n with
    | zero => simpa using Signed.unit P
    | succ n ih =>
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul,← T_add]
      exact ih.mul hi
  by_cases hl : 0 ≤ l
  · have he := aux 1 (by rw [← h.machine];exact Signed.letter P 0) l.toNat
    rw [show (l.toNat:Int)*1=l by omega] at he;exact he
  · have he := aux (-1) (h.neg_one hk ho) (-l).toNat
    rw [show ((-l).toNat:Int)* -1=l by omega] at he;exact he

theorem Layout.signed_U (h : Layout P) (hk : K P = 0) (ho : delta P%2 = 1) :
    Signed P (U P) (1+offset P false) ∧ Signed P (Uinv P) (-(1+offset P false)) := by
  have ht := h.signed_T hk ho
  have hb : Signed P (back P) (-1) := by
    obtain ⟨w,hw,hl⟩ := ((ht (bridge P false)).mul (Signed.letter P 2)).mul (ht (bridge P true))
    refine ⟨w,hw,?_⟩
    have he := Int.dvd_add hl (Int.dvd_refl (circumference P:Int))
    rw [show _ + (circumference P:Int) = (w.length:Int) - -1 by
      unfold circumference;omega] at he
    exact he
  constructor
  · have he := ((ht (alpha P)).mul (Signed.letter P 1)).mul (ht (beta P))
    rw [show alpha P+1+beta P=1+offset P false by unfold beta;omega] at he
    exact he
  · have he := ((ht (-beta P)).mul hb).mul (ht (-alpha P))
    rw [show -beta P+ -1+ -alpha P= -(1+offset P false) by unfold beta;omega] at he
    exact he

theorem coprime_prod {x y z : Int} (hx : Nat.gcd x.natAbs y.natAbs = 1)
    (hy : Nat.gcd x.natAbs z.natAbs = 1) : Nat.gcd x.natAbs (y*z).natAbs = 1 := by
  rw [Int.natAbs_mul,Nat.gcd_mul_right_right_of_gcd_eq_one hx,hy]

theorem coprime_sub {x y z : Int} (hx : Nat.gcd x.natAbs y.natAbs = 1)
    (he : z = x-y) : Nat.gcd x.natAbs z.natAbs = 1 := by
  apply Nat.eq_one_of_dvd_one
  rw [←hx]
  let d := Nat.gcd x.natAbs z.natAbs
  have ha : (d:Int) ∣ x := by rw [← Int.dvd_natAbs,Int.ofNat_dvd];exact Nat.gcd_dvd_left _ _
  have hb : (d:Int) ∣ z := by rw [← Int.dvd_natAbs,Int.ofNat_dvd];exact Nat.gcd_dvd_right _ _
  apply Nat.dvd_gcd (Nat.gcd_dvd_left _ _)
  apply Int.ofNat_dvd.mp
  rw [Int.dvd_natAbs,show y=x-z by omega]
  exact Int.dvd_sub ha hb

theorem Level.coprime (h : Level P n) (hk : K P = 0) (hc : common P = 1) :
    Nat.gcd (circumference P) (32*delta P*(1+offset P true)).natAbs = 1 := by
  let l : Int := circumference P
  let a := 1+offset P false
  let b := 1+offset P true
  have hl : l = a+b := by unfold l a b;rw [h.duration hk];omega
  have hb : Nat.gcd l.natAbs b.natAbs = 1 := by
    have hh : Nat.gcd b.natAbs a.natAbs = 1 := by rw [Nat.gcd_comm];exact hc
    rw [Nat.gcd_comm]
    rw [← Int.natAbs_neg a] at hh
    exact coprime_sub (y := -a) (x := b) (z := l) hh (by omega)
  have h2 : Nat.gcd l.natAbs 2 = 1 := by
    have he := h.diff
    unfold a b at hl;unfold delta at he
    rw [Nat.gcd_comm,Nat.gcd_add_one]
    rw [show l.natAbs%2=1 by omega];rfl
  have h2' : Nat.gcd l.natAbs (2:Int).natAbs = 1 := h2
  have hd := coprime_sub (coprime_prod h2' hb) (z := delta P)
    (by unfold a b at *;unfold delta;omega)
  have h4 := coprime_prod h2' h2'
  have h32 := coprime_prod (coprime_prod h4 h4) h2'
  exact coprime_prod (coprime_prod h32 hd) hb

theorem Level.from_signed (h : Level P n) (hk : K P = 0) (hc : common P = 1)
    (hi : Signed P id l) (hd : l ∣ 32*delta P*(1+offset P true)) : HasClass P .II := by
  apply Singleton.yes_class
  · apply (nonzero_iff_gcd_one _).mpr
    refine ⟨fun _ _ => Nat.one_dvd _,?_⟩
    intro d hm
    have h₀ := hm _ (h.positive hk)
    obtain ⟨w,hw,hl⟩ := hi
    have h₁ := hm _ (Singleton.build_id ⟨w,rfl,rfl⟩ (h.bounded w) hw)
    have hv := Int.dvd_trans (Int.ofNat_dvd.mpr h₀) hl
    have ht : (d:Int) ∣ l := by
      rw [show l = (w.length:Int)-((w.length:Int)-l) by omega]
      exact Int.dvd_sub (Int.ofNat_dvd.mpr h₁) hv
    rw [← h.coprime hk hc]
    apply Nat.dvd_gcd h₀
    apply Int.ofNat_dvd.mp
    rw [Int.dvd_natAbs]
    exact Int.dvd_trans ht hd
  · rintro m j ⟨w,_,hw⟩
    by_cases he : m = zero
    · exact he
    have hs : spectrum P m := spectrum_shift
      ((spectrum_iff_length P _).mpr ⟨2*w.length,(interleaving P false m _).mpr
        ⟨w.length,rfl,⟨w,rfl,hw⟩,⟨w,rfl,hw⟩⟩⟩)
    exact h.suffix ⟨m,hs,he⟩ hw

end ClockSpectra.EqualAffine
