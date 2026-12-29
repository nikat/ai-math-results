import ClockSpectra.ExtraShift

/-! A parent without a self-copy over a constant negative shift.
Either it too is constant, or two copies of it with an optional unit
shift between them give a constant. The second alternative forces an
even parent count in every identity. -/
namespace ClockSpectra.Extra
open Profile Same ClockSpectra.Singleton
variable {P : Rules} {q : Nat}

structure Direct (P : Rules) (q : Nat) : Prop extends Source P 0 1 q where
  above : (P 1).count 1 = 0
  split : Shift P 0 (1-(q:Int))

def lo (P : Rules) (q : Nat) := mass q (stripe true (P 1))
def hi (P : Rules) (q : Nat) := mass q (stripe false (P 1))
def delta (P : Rules) (q : Nat) : Int := (parity (P 1)).toNat + lo P q - hi P q

theorem lo_hi (P : Rules) (q : Nat) : lo P q + hi P q = mass q (P 1) := by
  rw [Int.add_comm];exact mass_halves ..

theorem delta_mul (P : Rules) (q : Nat) : (q:Int) ∣ delta P q := by
  refine ⟨((stripe false (P 1)).count 0 : Int) - (stripe true (P 1)).count 0,?_⟩
  have he : (stripe false (P 1)).length =
      (stripe true (P 1)).length + (parity (P 1)).toNat := by
    have := stripe_lengths (P 1)
    cases h : parity (P 1) <;> simp [parity] at h <;> simp <;> omega
  unfold delta lo hi mass
  rw [Int.mul_sub,Int.mul_comm (q:Int),Int.mul_comm (q:Int)]
  simp;omega

theorem Direct.sections (h : Direct P q) :
    Sections (op P true (P 1)) (parity (P 1)) (T (lo P q)) (T (hi P q)) := by
  have aux (u : W) (hu : 1 ∉ u) : op P true (u.flatMap P) = T (mass q u) := by
    induction u with
    | nil => simp [mass]
    | cons i u ih =>
      simp only [List.mem_cons,not_or] at hu
      rw [List.flatMap_cons,op_append,ih hu.2,mass_cons]
      rcases h.cover i with rfl|rfl|rfl
      · rw [h.split.act,T_add]; simp [mass]
      · exact (hu.1 rfl).elim
      · rw [h.toSource.unit.act,T_add];simp [mass]
  intro x p
  rw [op_step,sweep_stripe,aux _ (fun hx => List.count_eq_zero.mp h.above
    (Terminal.stripe_sub _ _ _ hx))]
  cases x <;> rfl

theorem Direct.bounded (h : Direct P q) : Bounded P (P 1) := by
  apply bounded_letters.mpr
  intro i hi
  rcases h.cover i with rfl|rfl|rfl
  · exact NonErase.source_bound h.split.bounded
  · exact (List.count_eq_zero.mp h.above hi).elim
  · exact NonErase.source_bound h.toSource.unit.bounded

theorem sections_T {f : Act} {r : Bool} {a b : Int}
    (hs : Sections f r (T a) (T b)) (hd : (r.toNat : Int) + a - b = 0) :
    f = T (a+b) := by
  have hh : digit (a+b) = r := by unfold digit;cases r <;> simp at * <;> omega
  funext p
  obtain ⟨x,u,rfl⟩ : ∃ x u, p = prepend x u := by
    refine ⟨p 0,shift p,?_⟩;funext i; cases i <;> rfl
  rw [hs,T_step,hh]
  cases x
  · rw [show carry (a+b) false = a by unfold carry;cases r <;> simp at * <;> omega];rfl
  · rw [show carry (a+b) true = b by unfold carry;cases r <;> simp at * <;> omega];rfl

theorem Direct.shift (h : Direct P q) (hd : delta P q = 0) :
    Shift P 1 (mass q (P 1)) :=
  ⟨h.bounded,(sections_T h.sections hd).trans (congrArg T (lo_hi ..))⟩

theorem Direct.twice (h : Direct P q) :
    ∃ b m, Creates P b m ∧ m - (b:Int) = 2 * drift P q := by
  let f := op P true (P 1)
  have hs : Sections f (parity (P 1)) (T (lo P q)) (T (hi P q)) := h.sections
  have hu := h.toSource.unit
  have hh := lo_hi P q
  unfold drift
  cases he : parity (P 1) <;> rw [he] at hs
  · have ht := (hs.join (T_sections 1)).join hs
    have ht' : Sections (f ⋆ T 1 ⋆ f) true (T (lo P q + hi P q)) (T (hi P q + 1 + lo P q)) := by
      simpa [pick,digit] using ht
    have eq := sections_T ht' (by simp;omega)
    refine ⟨_,lo P q + hi P q + (hi P q + 1 + lo P q),⟨_,((built_one P 1).mul (built_one P 2)).mul (built_one P 1),
      bounded_append.mpr ⟨bounded_append.mpr ⟨h.bounded,hu.bounded⟩,h.bounded⟩,?_⟩,by omega⟩
    rw [op_append,op_append,hu.act]
    exact eq
  · have ht := hs.join hs
    have ht' : Sections (f ⋆ f) false (T (lo P q + hi P q)) (T (hi P q + lo P q)) := by
      simpa [pick] using ht
    have eq := sections_T ht' (by simp;omega)
    refine ⟨_,lo P q + hi P q + (hi P q + lo P q),⟨_,(built_one P 1).mul (built_one P 1),
      bounded_append.mpr ⟨h.bounded,h.bounded⟩,?_⟩,by omega⟩
    rw [op_append]
    exact eq

theorem Direct.stats (h : Direct P q) (u : W) :
    ∃ k : Int, D (op P true (u.flatMap P)) (parity (u.flatMap P)) (k*delta P q) ∧
      k%2 = (u.count 1 : Int)%2 := by
  induction u with
  | nil => exact ⟨0,by simpa [digit] using D.unit 0,rfl⟩
  | cons i u ih =>
    obtain ⟨k,hk,hp⟩ := ih
    rw [List.flatMap_cons,op_append,parity_append]
    have he (a : Int) (ha : Shift P i a) :
        D (op P true (P i)) (parity (P i)) 0 := by
      have hh : digit a = parity (P i) := by
        have he := congrFun (congrFun ha.act zero) 0
        simpa [op,norm,action,history,run,T,zero] using he.symm
      rw [ha.act,← hh]
      exact D.unit _
    rcases h.cover i with rfl|rfl|rfl
    · refine ⟨sign (parity (P 0)) k,((he _ h.split).comp hk).reindex ?_,?_⟩
      · cases parity (P 0) <;> simp [sign,Int.neg_mul]
      · cases parity (P 0) <;> simp [sign] <;> omega
    · have hm : D (op P true (P 1)) (parity (P 1)) (delta P q) :=
        ⟨_,_,_,_,h.sections,.unit _,.unit _,rfl⟩
      refine ⟨1 + sign (parity (P 1)) k,(hm.comp hk).reindex ?_,?_⟩
      · cases parity (P 1) <;> simp [sign,Int.add_mul,Int.neg_mul]
      · cases parity (P 1) <;> simp [sign] <;> omega
    · refine ⟨sign (parity (P 2)) k,((he _ h.toSource.unit).comp hk).reindex ?_,?_⟩
      · cases parity (P 2) <;> simp [sign,Int.neg_mul]
      · cases parity (P 2) <;> simp [sign] <;> omega


theorem Direct.upper (h : Direct P q) (hn : nonzero P) : HasClass P .II := by
  apply yes_class hn
  intro m n ht
  funext i
  induction i generalizing m n with
  | zero =>
    obtain ⟨u,_,hu⟩ := ht
    obtain ⟨k,hk,_⟩ := h.stats u
    have he := hk.translated (token_op hu)
    cases hm : m 0
    · rfl
    · rw [hm] at he
      have hd : (q:Int) ∣ 1 := by
        rw [← (show k*delta P q = 1 from he)]
        exact Int.dvd_mul_of_dvd_right (delta_mul _ _)
      have := Int.le_of_dvd (by decide : (0:Int)<1) hd
      have := h.large
      omega
  | succ i ih =>
    obtain ⟨w,_,hw⟩ := ht
    have hw' := realizes_step hw false
    rw [sweep_stripe] at hw'
    exact ih (ClockSpectra.shift m) _ ⟨_,rfl,hw'⟩

theorem Direct.bad (h : Direct P q) (hd : delta P q ≠ 0)
    (hg : Nat.gcd q (2*drift P q).natAbs ≠ 1) : HasClass P .I := by
  let d := Nat.gcd q (2*drift P q).natAbs
  have hq : d ∣ q := Nat.gcd_dvd_left _ _
  have hd' : (d:Int) ∣ 2*drift P q := Int.natAbs_dvd_natAbs.mp (Nat.gcd_dvd_right _ _)
  have hl := Nat.pos_of_dvd_of_pos hq (Nat.lt_trans (by decide : 0 < 1) h.large)
  apply obstruction (show 1 < d by omega)
  intro u ht
  obtain ⟨hm,hc⟩ := h.toSource.flat u
  rw [h.above,Nat.mul_zero] at hc
  rw [h.toSource.lower hc ht] at hm
  obtain ⟨k,hk,hp⟩ := h.stats u
  have he : k*delta P q = 0 := hk.translated (token_op ht)
  have := (Int.mul_eq_zero.mp he).resolve_right hd
  have hm' : (u.count 1 : Int) = (u.count 1 / 2 : Int)*2 := by omega
  have hx : (d:Int) ∣ (u.count 1 : Int) * drift P q := by
    rw [hm',Int.mul_assoc]
    exact Int.dvd_mul_of_dvd_right hd'
  apply (mass_div hq).mp
  rw [show mass q u = -(u.count 1 * drift P q) by omega]
  exact Int.dvd_neg.mpr hx

def directClass (P : Rules) (q : Nat) : Label :=
  if delta P q = 0 then
    if Nat.gcd q (drift P q).natAbs = 1 then .II else .I
  else if Nat.gcd q (2*drift P q).natAbs = 1 then .II else .I

theorem Direct.correct (h : Direct P q) : HasClass P (directClass P q) := by
  unfold directClass
  split
  next hd =>
    split
    next hg => exact constant_yes h.split h.large (h.shift hd) h.toSource.unit hg
    next hg => exact h.toSource.direct h.above hg
  next hd =>
    split
    next hg =>
      obtain ⟨b,m,hm,hb⟩ := h.twice
      exact h.upper (block_yes h.split h.large hm h.toSource.unit (by rw [hb,hg]))
    next hg => exact h.bad hd hg

end ClockSpectra.Extra

