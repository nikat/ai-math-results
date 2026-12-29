import ClockSpectra.ExtraParent

/-! Constant-displacement branches. -/
namespace ClockSpectra.Extra
open Profile Same Opposite ClockSpectra.Singleton

variable {P : Rules} {i j : Letter} {q : Nat} {u w : W} {m n : Int}

structure Shift (P : Rules) (i : Letter) (m : Int) : Prop where
  bounded : Bounded P (P i)
  act : op P true (P i) = T m

private theorem shift_aux {X B C : Letter} (h : Base P X B C 1)
    (hc : (P X).count X = 2) (hp : 2 < (P X).length)
    (hd : (stripe true (P X)).count X = 1) : Shift P X (2 - ((P X).length : Int)) := by
  let a := stripe true (P X)
  let b := stripe false (P X)
  have sa : sweep P (true ^^ false) (P X) = Singleton.unpack P X C (bins X B 1 a) := by
    rw [h.unpack];exact sweep_stripe ..
  have sb : sweep P (true ^^ true) (P X) = Singleton.unpack P X C (bins X B 1 b) := by
    rw [h.unpack];exact sweep_stripe ..
  have size : a.length + b.length = (P X).length := by
    unfold a b
    have := stripe_lengths (P X)
    omega
  have cnt : a.count X + b.count X = 2 := (stripes_count X (P X)).trans hc
  have len₀ := bins_len X B 1 a
  have len₁ := bins_len X B 1 b
  have low₀ := (bins_size X B a h.pos).2 rfl
  have low₁ := (bins_size X B b h.pos).2 rfl
  have diff : b.length = a.length + (parity (P X)).toNat := by
    unfold a b
    have := stripe_lengths (P X)
    cases he : parity (P X) <;> simp [parity] at he <;> simp <;> omega
  have pos₀ : 0 < a.length := by unfold a;have := stripe_lengths (P X);omega
  have pos₁ : 0 < b.length := by unfold b;have := stripe_lengths (P X);omega

  have two (v : List Nat) (h : v.length = 2) : ∃ i j, v=[i,j] := by
    match v with
    | [a,b] => exact ⟨_,_,rfl⟩
    | [] | [_] | _::_::_::_ => simp at h
  change a.count X = 1 at hd
  obtain ⟨i,j,ha⟩ := two (bins X B 1 a) (by omega)
  obtain ⟨g,t,hb⟩ := two (bins X B 1 b) (by omega)
  rw [ha] at sa len₀ low₀
  rw [hb] at sb len₁ low₁
  simp only [List.length_cons,List.length_nil,List.sum_cons,List.sum_nil] at len₀ len₁ low₀ low₁
  let l := fun x : Bool => if x then g else i
  let u := fun x : Bool => if x then t else j
  have split : Split P X B C 1 l u := by
    refine ⟨h,fun x => ?_,?_⟩
    · cases x
      · exact sa
      · exact sb
    · simp [letters,l,u];omega
  have he : numer (parity (P X)) u = denom l := by
    simp [numer,denom,u,l]; omega

  constructor
  · simpa [block,shifts] using split.bounded (i := 0) (j := 0) (by omega)
  · rw [split.constant he]
    congr 1; simp [letters,l,u]; omega

theorem Source.shift (h : Source P i j q) (hd : (stripe true (P i)).count i = 1) :
    Shift P i (1-(q:Int)) := by
  have hq : clone P j i = P i := by simp [clone,h.ne]
  have hh := shift_aux h.base (by rw [hq,h.two]) (by rw [hq,h.len]; exact Nat.succ_lt_succ h.large)
    (by rw [hq,hd])
  obtain ⟨⟨K,hK⟩,he⟩ := hh
  rw [hq] at hK he
  constructor
  · exact ⟨K,fun xs => by rw [← h.same h.closed]; exact hK xs⟩
  · rw [h.action h.closed,he,h.len];congr 1; omega

theorem Source.unit (h : Source P i j q) : Shift P 2 1 := by
  obtain ⟨K,hK⟩ := h.base.boundedC
  have ht := h.base.TC
  rw [h.base.copy] at ht hK
  constructor
  · rw [h.copy]
    exact ⟨K, fun xs => by rw [← h.same (by simp [Ne.symm h.nc])];exact hK xs⟩
  · rw [h.copy,h.action (by simp [Ne.symm h.nc])]
    exact ht

def Creates (P : Rules) (k : Nat) (m : Int) :=
  ∃ v, Built P k v ∧ Bounded P v ∧ op P true v = T m

theorem Shift.create (h : Shift P i m) : Creates P 1 m :=
  ⟨_,built_one _ _,h.bounded,h.act⟩

theorem Creates.add {a b} (ha : Creates P a m) (hb : Creates P b n) :
    Creates P (a+b) (m+n) := by
  obtain ⟨u,hu,hbu,hm⟩ := ha
  obtain ⟨v,hv,hbv,hn⟩ := hb
  exact ⟨_,hu.mul hv,bounded_append.mpr ⟨hbu,hbv⟩,by rw [op_append,hm,hn,T_add]⟩

theorem Shift.many (h : Shift P i m) (k : Nat) : Creates P k (k*m) := by
  induction k with
  | zero => exact ⟨[],⟨[],rfl,rfl⟩,(realizes_nil P).1,by simp⟩
  | succ k ih => simpa [Int.add_mul] using ih.add h.create

theorem Creates.id {a} (ha : Creates P a m) (hm : m = 0) : TokenLength P zero a := by
  obtain ⟨_,hu,hb,he⟩ := ha
  exact build_id hu hb (by rw [he,hm,T_zero])

theorem block_yes {b : Nat} (ha : Shift P 0 (1-(q:Int))) (hq : 1 < q)
    (hb : Creates P b m) (hc : Shift P 2 1)
    (hg : Nat.gcd q (m-b).natAbs = 1) : nonzero P := by
  apply (nonzero_iff_gcd_one P).mpr
  refine ⟨fun n _ => Nat.one_dvd n,fun d hd => ?_⟩
  have hq' := hd _ ((ha.create.add (hc.many (q-1))).id (by rw [Int.mul_one]; omega))
  rw [show 1+(q-1)=q by omega] at hq'
  let k := m.natAbs + 1
  let j := ((k:Int)*((q:Int)-1)-m).toNat
  have hj : (j:Int) = (k:Int)*((q:Int)-1)-m := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ (q:Int)-1 by omega) (show 0 ≤ (k:Int) by omega)
    rw [Int.mul_one] at this
    unfold j
    unfold k at *
    omega
  have he := hd _ (((ha.many k).add hb).add (hc.many j) |>.id (by
    rw [Int.mul_sub,Int.mul_one,Int.mul_one,hj,Int.mul_sub,Int.mul_one];omega))
  have hd' : (d:Int) ∣ m-b := by
    have hx : (d:Int) ∣ (k:Int)*q := Int.dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hq')
    have hn := Int.dvd_sub hx (Int.ofNat_dvd.mpr he)
    rw [Int.mul_sub,Int.mul_one] at hj
    rwa [show (k:Int)*q - (↑(k+b+j):Int) = m-b by omega] at hn
  have hr : d ∣ (m-b).natAbs := Int.natAbs_dvd_natAbs.mpr hd'
  exact hg ▸ Nat.dvd_gcd hq' hr

theorem constant_yes (ha : Shift P 0 (1-(q:Int))) (hq : 1 < q)
    (hb : Shift P 1 m) (hc : Shift P 2 1)
    (hg : Nat.gcd q (m-1).natAbs = 1) : HasClass P .II := by
  apply yes_class
  · exact block_yes ha hq hb.create hc (by simpa using hg)
  · rintro s _ ⟨w,_,hw⟩
    have aux (u : W) : ∃ l, op P true (u.flatMap P) = T l := by
      induction u with
      | nil => exact ⟨0,by simp⟩
      | cons i u ih =>
        obtain ⟨l,hl⟩ := ih
        rw [List.flatMap_cons,op_append,hl]
        rcases (by decide : ∀ i : Letter, i=0 ∨ i=1 ∨ i=2) i with rfl|rfl|rfl
        · exact ⟨_,by rw [ha.act,T_add]⟩
        · exact ⟨_,by rw [hb.act,T_add]⟩
        · exact ⟨_,by rw [hc.act,T_add]⟩
    obtain ⟨l,hl⟩ := aux w
    have ht := token_op hw
    rw [hl] at ht
    have hz := ((Grade.unit _).translation ht).1
    rw [hz,T_zero] at ht
    funext n
    simpa [zero,ClockSpectra.add] using (congrFun (ht zero) n).symm

end ClockSpectra.Extra
