import ClockSpectra.GeneralSameDefs

/-! Normalization, the first two displacement statistics, and the
exclusion criteria for every nonzero central gap. -/
namespace ClockSpectra.Same

variable {α : Type} {P : Table α} {X Y E : α} {s : Bool} {b : Shape}

private theorem norm_active (b : Shape) (r : Bool) (f : Act) :
    T (carry b.A false) ⋆ double f b.l b.m b.u ⋆ T (carry (b.B r) (b.z ^^ r)) =
      T b.A ⋆ f ⋆ T (b.B r) ⋆ T (b.d r) ⋆ (T b.A ⋆ f ⋆ T (b.B r)) := by
  have a : carry b.A false + b.l = b.A := by
    unfold carry Shape.A; cases b.z <;> simp <;> omega
  have u : (b.u : Int) + carry (b.B r) (b.z ^^ r) = b.B r := by
    unfold carry Shape.B; cases b.z ^^ r <;> simp <;> omega
  have m : b.B r + (b.d r + b.A) = (b.m : Int) := by unfold Shape.d; omega
  unfold double
  simp only [← assoc,T_add,a]
  have merge (g : Act) (i j : Int) : g ⋆ T i ⋆ T j = g ⋆ T (i+j) := by rw [assoc,T_add]
  rw [merge,merge,merge,u,m]

private theorem norm_inactive (b : Shape) (r : Bool) :
    T (carry b.A true) ⋆ T b.v ⋆ T (carry (b.B r) ((!b.z) ^^ r)) = T b.e := by
  rw [T_add,T_add]; congr 1
  unfold carry Shape.A Shape.B Shape.e
  cases b.z <;> cases r <;> simp <;> omega

theorem Data.normalized (h : Data P X Y E s b) :
    chain (T b.A ⋆ op P s (P X) ⋆ T (b.B (parity (P X)))) (b.d (parity (P X))) b.e := by
  have ha : digit b.A = b.z := by unfold digit Shape.A; cases b.z <;> simp <;> omega
  have hb (r : Bool) : digit (b.B r) = (b.z ^^ r) := by
    unfold digit Shape.B; cases b.z ^^ r <;> simp <;> omega
  intro x p
  change T _ (op P s (P X) (T _ (prepend x p))) = _
  rw [T_step,ha,h.upper_op,T_step,hb]
  cases x
  · rw [Bool.false_xor,ite_eq_left_iff.mpr (by simp)]
    have eq := congrFun (norm_active b (parity (P X)) (op P s (P X))) p
    rw [Bool.xor_self]
    exact congrArg (prepend false) eq
  · rw [Bool.true_xor,ite_eq_right_iff.mpr (by simp)]
    have eq := congrFun (norm_inactive b (parity (P X))) p
    rw [show ((!b.z) ^^ parity (P X) ^^ (b.z ^^ parity (P X))) = true by simp]
    exact congrArg (prepend true) eq

theorem Data.upper_grade (h : Data P X Y E s b) (hd : b.d (parity (P X)) ≠ 0) :
    Grade (op P s (P X)) (-(b.size : Int)) := by
  have hg := ((h.normalized.grade hd).left (-b.A)).right (-b.B (parity (P X)))
  simp only [← assoc,T_add] at hg
  rw [assoc,T_add] at hg
  rw [show -b.A + b.A = 0 by omega,show b.B (parity (P X)) + -b.B (parity (P X)) = 0 by omega,T_zero,left_id,right_id] at hg
  exact hg.reindex (by unfold Shape.size Shape.d Shape.e; omega)


private theorem double_stats {f : Act} {r : Bool}
    (hf : D f r (b.delta r)) :
    ∃ t, D (double f b.l b.m b.u) t (b.tau r) := by
  have d := ((((D.unit b.l).comp hf).comp (D.unit b.m)).comp hf).comp (D.unit b.u)
  refine ⟨_,d.reindex ?_⟩
  have sg (x : Bool) : sign x 0 = 0 := by cases x <;> rfl
  rw [Shape.tau,Shape.gap_parity]
  simp only [sg,Int.add_zero,Int.zero_add]
  cases digit b.l <;> cases digit b.m <;> cases r <;> simp [sign] <;> omega

private theorem upper_stats {f : Act} {r : Bool}
    (hf : Grade f (-(b.size : Int)))
    (hs : ∀ x p, f (prepend x p) = prepend (x ^^ r)
      ((if x = b.z then double f b.l b.m b.u else T b.v) p)) :
    Law f (b.delta r) (b.tau r) := by
  have hh := ((((Grade.unit b.l).comp hf).comp (Grade.unit b.m)).comp hf).comp (Grade.unit b.u)
  cases hz : b.z
  · have sec : Sections f r (double f b.l b.m b.u) (T b.v) := by
      intro x p; rw [hs,hz]; cases x <;> rfl
    have hd : D f r (b.delta r) := by
      refine ⟨_,_,_,_,sec,hh,.unit _,?_⟩
      unfold Shape.delta Shape.sigma Shape.d Shape.A Shape.B Shape.e Shape.size
      rw [hz]; cases r <;> simp [sign] <;> omega
    obtain ⟨t,ht⟩ := double_stats hd
    refine ⟨_,_,_,1,1,0,t,digit b.v,sec,?_,?_,?_,rfl⟩
    · rw [Int.one_mul]; exact hd
    · rw [Int.one_mul]; exact ht
    · rw [Int.zero_mul]; exact D.unit _
  · have sec : Sections f r (T b.v) (double f b.l b.m b.u) := by
      intro x p; rw [hs,hz]; cases x <;> rfl
    have hd : D f r (b.delta r) := by
      refine ⟨_,_,_,_,sec,.unit _,hh,?_⟩
      unfold Shape.delta Shape.sigma Shape.d Shape.A Shape.B Shape.e Shape.size
      rw [hz]; cases r <;> simp [sign] <;> omega
    obtain ⟨t,ht⟩ := double_stats hd
    refine ⟨_,_,_,1,0,1,digit b.v,t,sec,?_,?_,?_,rfl⟩
    · rw [Int.one_mul]; exact hd
    · rw [Int.zero_mul]; exact D.unit _
    · rw [Int.one_mul]; exact ht

theorem Data.law (h : Data P X Y E s b) (hd : b.d (parity (P X)) ≠ 0) (w : List α) :
    Law (op P s (w.flatMap P)) (b.delta (parity (P X))) (b.tau (parity (P X))) := by
  have idLaw (t v : Int) : Law id t v := by simpa using Law.unit t v 0
  induction w with
  | nil => rw [List.flatMap_nil,op_nil]; exact idLaw _ _
  | cons i w ih =>
    rw [List.flatMap_cons,op_append]
    apply Law.comp _ ih
    rcases h.cover i with rfl|rfl|rfl
    · exact upper_stats (h.upper_grade hd) h.upper_op
    · rw [h.lower_op]; exact Law.unit _ _ _
    · rw [h.erase,op_nil]; exact idLaw _ _


theorem Data.two_bits (h : Data P X Y E s b) (hd : b.d (parity (P X)) ≠ 0)
    {m : Mask} {n : Nat} (ht : TokenLength P m n) :
    m 1 = false ∧ (m 0 = true → b.hit (parity (P X)) = true) := by
  obtain ⟨w,_,hw⟩ := ht
  have even (r : Bool) : b.tau r % 2 = 0 := by
    unfold Shape.tau sign
    split
    · rfl
    · split <;> omega
  obtain ⟨h₁,h₂⟩ := (h.law hd w).bits (op_realizes s hw) (even _)
  refine ⟨h₁,fun h₀ => ?_⟩
  obtain ⟨hs,hz⟩ := h₂ h₀
  unfold Shape.hit
  apply Bool.and_eq_true_iff.mpr
  constructor
  · unfold Shape.tau at hz
    split at hz
    · assumption
    · unfold sign at hz
      split at hz <;> omega
  · unfold Shape.delta sign at hs
    apply decide_eq_true
    split at hs <;> omega

theorem Data.exclusion (h : Data P X Y E s b) (hd : b.d (parity (P X)) ≠ 0)
    {m : Mask} {n : Nat} (ht : TokenLength P m n) :
    m = zero ∨ (m = pulse ∧ b.hit (parity (P X)) = true) := by
  have end' (j : Nat) : m (j+1) = false := by
    induction j generalizing m n with
    | zero => exact (h.two_bits hd ht).1
    | succ j ih =>
      obtain ⟨w,_,hw⟩ := ht
      have h' := realizes_step hw false
      rw [sweep_stripe] at h'
      exact ih (m := shift m) (n := _) ⟨_,rfl,h'⟩
  cases h₀ : m 0
  · left
    funext j
    cases j with
    | zero => exact h₀
    | succ j => exact end' j
  · right
    refine ⟨?_,(h.two_bits hd ht).2 h₀⟩
    funext j
    cases j with
    | zero => exact h₀
    | succ j => exact end' j

end ClockSpectra.Same
