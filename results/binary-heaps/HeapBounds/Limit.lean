import HeapBounds.Variational
namespace HeapBounds
open Filter Topology Finset
/-- Admissibility at a given input size includes a choice of the initial
tree and a label-safe comparison program producing the complete shape. -/
def AdmissibleAt (n : ℕ) (p : Prog) : Prop :=
  ∃ (h : ℕ) (t : Tree), Complete h t ∧ Fits n t ∧ t.keys.length = n ∧ Good n t p

noncomputable def optCost (n : ℕ) : ℝ :=
  sInf {z : ℝ | ∃ p : Prog, AdmissibleAt n p ∧ mean n p = z}

/-- The infimum over all finite programs is attained, because the total
over the finite sample space is a natural number. -/
theorem optCost_min (n : ℕ) :
    ∃ p, AdmissibleAt n p ∧ mean n p = optCost n ∧
      ∀ q, AdmissibleAt n q → optCost n ≤ mean n q := by
  classical
  let total (p : Prog) := ∑ σ : Ranks n, p.cost (value σ)
  have asRatio (p : Prog) : mean n p = (total p : ℝ) / (Fintype.card (Ranks n) : ℝ) := by
    simp [total,mean]
  have existsCost : ∃ k : ℕ, ∃ p, AdmissibleAt n p ∧ total p = k := by
    obtain ⟨h,t,ht,ft,len⟩ := complete_exists n
    obtain ⟨p,g,_⟩ := fallback n t
    exact ⟨total p,p,⟨h,t,ht,ft,len,g⟩,rfl⟩
  obtain ⟨p,hp,cost⟩ := Nat.find_spec existsCost
  have least (q : Prog) (hq : AdmissibleAt n q) : mean n p ≤ mean n q := by
    rw [asRatio,asRatio]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast (cost.trans_le (Nat.find_min' existsCost ⟨q,hq,rfl⟩))
  have h : optCost n = mean n p := by
    apply IsLeast.csInf_eq
    refine ⟨⟨p,hp,rfl⟩,?_⟩
    rintro _ ⟨q,hq,rfl⟩
    exact least q hq
  exact ⟨p,hp,h.symm,by rw [h]; exact least⟩

theorem optCost_nonneg (n : ℕ) : 0 ≤ optCost n := by
  obtain ⟨p,_,heq,_⟩ := optCost_min n
  rw [← heq,mean]
  exact div_nonneg (sum_nonneg (fun _ _ => by positivity)) (by positivity)

theorem optCost_le {n : ℕ} {p : Prog} (hp : AdmissibleAt n p) : optCost n ≤ mean n p := by
  obtain ⟨_,_,_,least⟩ := optCost_min n
  exact least p hp

/-- The exact minimum with the upper-level cost allowance. -/
noncomputable def adjustedOpt (k : ℕ) : ℝ :=
  (optCost (2^k-1) + 2 * ((k : ℝ) + 2)) / (2 : ℝ)^k

theorem adjustedOpt_witness (k : ℕ) :
    ∃ (t : Tree) (p : Prog), Perfect k t ∧ Fits t.keys.length t ∧
      Good t.keys.length t p ∧ mean t.keys.length p + 2 * ((k : ℝ) + 2) =
        adjustedOpt k * (2 : ℝ)^k := by
  obtain ⟨p,⟨_,t,ht,ft,len,g⟩,eq,_⟩ := optCost_min (2^k-1)
  have count : t.keys.length + 1 = 2^k := by
    rw [len, Nat.sub_add_cancel (Nat.two_pow_pos k)]
  refine ⟨t,p,ht.perfect_of_count count,?_⟩
  rw [len]
  exact ⟨ft,g,by rw [eq,adjustedOpt, div_mul_cancel₀ _ (by positivity)]⟩

theorem adjustedOpt_feasible (k : ℕ) : PerfectRate (adjustedOpt k) := by
  obtain ⟨t,p,ht,ft,g,eq⟩ := adjustedOpt_witness k
  exact ⟨k,t,p,ht,ft,g,eq.le⟩

theorem adjustedOpt_le_of_packet {k : ℕ} {c : ℝ} (hc : Packet k c) : adjustedOpt k ≤ c := by
  obtain ⟨t,ht,ft,len⟩ := perfect_exists k
  obtain ⟨p,gp,b⟩ := hc _ t ht ft
  have hcomp : ∀ {h : ℕ} {s : Tree}, Perfect h s → Complete h s := by
    intro h s hs
    induction hs with
    | zero => exact .zero
    | step _ b a _ => exact .left a b
  have ho : optCost (2^k-1) ≤ mean (2^k-1) p := optCost_le ⟨k,t,hcomp ht,ft,len,gp⟩
  have cnt : (t.keys.length : ℝ) + 1 = (2 : ℝ)^k := by exact_mod_cast ht.count
  rw [cnt] at b
  exact (div_le_iff₀ (by positivity)).mpr (le_sub_iff_add_le.mp (ho.trans b))

theorem adjustedOpt_antitone : Antitone adjustedOpt := by
  intro k h le
  obtain ⟨s,p,hs,fs,g,eq⟩ := adjustedOpt_witness k
  have base : Packet k (adjustedOpt k) := by
    intro n t ht ft
    obtain ⟨q,gq,cost⟩ := embed_perfect_eq hs ht fs ft g
    have cnt : (t.keys.length : ℝ) + 1 = (2 : ℝ)^k := by exact_mod_cast ht.count
    exact ⟨q,gq,by rw [cnt,cost]; exact le_sub_iff_add_le.mpr eq.le⟩
  exact adjustedOpt_le_of_packet (base.above le)

theorem adjustedOpt_limit :
    Tendsto adjustedOpt atTop (𝓝 (sInf {c : ℝ | Achievable c})) := by
  rw [variational]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun k =>
      hb.trans_le (csInf_le perfectRate_bddBelow (adjustedOpt_feasible k))
  · intro b hb
    obtain ⟨d,hd,db⟩ := exists_lt_of_csInf_lt ⟨4,perfectRate_four⟩ hb
    obtain ⟨k,base⟩ := PerfectRate.packet hd
    exact (eventually_ge_atTop k).mono fun _ hk =>
      (adjustedOpt_le_of_packet (base.above hk)).trans_lt db

private theorem allowance_vanishes :
    Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 2) / (2 : ℝ)^k) atTop (𝓝 0) := by
  have growth (k : ℕ) (hk : 4 ≤ k) : (k : ℝ)^2 ≤ (2 : ℝ)^k := by
    induction hk with
    | refl => norm_num
    | @step j h ih =>
      have h' : (4 : ℝ) ≤ j := by exact_mod_cast h
      rw [Nat.cast_succ,pow_succ (2 : ℝ) j]
      nlinarith [sq_nonneg ((j : ℝ) - 2)]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le (by positivity)
  · intro ε hε
    have big : ∀ᶠ k : ℕ in atTop, 4 / ε < (k : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    filter_upwards [big,eventually_ge_atTop 4] with k hk h4
    have kl : (4 : ℝ) ≤ k := by exact_mod_cast h4
    have hm := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hε).mp hk).le
      (Nat.cast_nonneg (α := ℝ) k)
    apply (div_lt_iff₀ (by positivity)).mpr
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left (growth k h4) hε.le)
    linarith

theorem perfect_optCost_limit :
    Tendsto (fun k : ℕ => optCost (2^k-1) / (2 : ℝ)^k)
      atTop (𝓝 (sInf {c : ℝ | Achievable c})) := by
  simpa only [adjustedOpt,add_div,add_sub_cancel_right,sub_zero]
    using adjustedOpt_limit.sub allowance_vanishes

/-- The optimal per-key cost is eventually below any strict upper bound
on the infimal achievable coefficient, along the entire input sequence. -/
theorem optCost_eventually_lt {b : ℝ} (hb : sInf {c : ℝ | Achievable c} < b) :
    ∀ᶠ n : ℕ in atTop, optCost n / (n : ℝ) < b := by
  obtain ⟨d,⟨D,a⟩,db⟩ := exists_lt_of_csInf_lt ⟨4,perfectRate_four.achievable⟩ hb
  have big : ∀ᶠ n : ℕ in atTop, D / (b-d) < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [big,eventually_gt_atTop 0] with n hn pos
  obtain ⟨h,t,p,ht,ft,len,gp,cost⟩ := a n
  have le : optCost n ≤ mean n p := optCost_le ⟨h,t,ht,ft,len,gp⟩
  apply (div_lt_iff₀ (by positivity)).mpr
  linarith [(div_lt_iff₀ (sub_pos.mpr db)).mp hn]

theorem optCost_eventually_eps (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, optCost n / (n : ℝ) < sInf {c : ℝ | Achievable c} + ε :=
  optCost_eventually_lt (lt_add_of_pos_right _ hε)

theorem perfect_per_key_limit :
    Tendsto (fun k : ℕ => optCost (2^k-1) / ((2^k-1 : ℕ) : ℝ))
      atTop (𝓝 (sInf {c : ℝ | Achievable c})) := by
  have grow : Tendsto (fun k : ℕ => 2^k-1 : ℕ → ℕ) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun k => by
      have h : k < 2^k := Nat.lt_two_pow_self
      change k ≤ _
      omega) tendsto_id
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [perfect_optCost_limit.eventually_const_lt hb,
      eventually_gt_atTop 0] with k hk pos
    have h : k < 2^k := Nat.lt_two_pow_self
    have pos' : 0 < 2^k-1 := by omega
    have le : ((2^k-1 : ℕ) : ℝ) ≤ (2 : ℝ)^k := by
      exact_mod_cast Nat.sub_le (2^k) 1
    exact lt_of_lt_of_le hk (div_le_div_of_nonneg_left (optCost_nonneg _) (by positivity) le)
  · exact fun _ hb => grow.eventually (optCost_eventually_lt hb)

/-- The same coefficient is the limsup over *all* sizes. This theorem
does not assert that the per-key optimum converges along all sizes. -/
theorem optCost_limsup :
    limsup (fun n : ℕ => optCost n / (n : ℝ)) atTop = sInf {c : ℝ | Achievable c} := by
  have upper : IsBoundedUnder (· ≤ ·) atTop (fun n : ℕ => optCost n / (n : ℝ)) :=
    isBoundedUnder_of_eventually_le ((optCost_eventually_eps 1 one_pos).mono
      fun _ h => h.le)
  have lower : IsCoboundedUnder (· ≤ ·) atTop (fun n : ℕ => optCost n / (n : ℝ)) :=
    IsCoboundedUnder.of_frequently_ge (a := 0) (Frequently.of_forall
      fun n => div_nonneg (optCost_nonneg n) (by positivity))
  apply le_antisymm
  · exact (limsup_le_iff lower upper).mpr (fun _ hb => optCost_eventually_lt hb)
  · apply le_of_forall_lt_imp_le_of_dense
    intro b hb
    refine le_limsup_of_frequently_le ?_ upper
    apply frequently_atTop.mpr
    intro N
    obtain ⟨k,hk,gt⟩ := ((eventually_ge_atTop N).and
      (perfect_per_key_limit.eventually_const_lt hb)).exists
    have h : k < 2^k := Nat.lt_two_pow_self
    exact ⟨2^k-1,by omega,gt.le⟩

end HeapBounds

#print axioms HeapBounds.optCost_min
#print axioms HeapBounds.adjustedOpt_antitone
#print axioms HeapBounds.adjustedOpt_limit
#print axioms HeapBounds.perfect_optCost_limit
#print axioms HeapBounds.optCost_eventually_eps
#print axioms HeapBounds.perfect_per_key_limit
#print axioms HeapBounds.optCost_limsup
