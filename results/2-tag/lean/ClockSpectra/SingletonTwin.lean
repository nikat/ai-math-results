import ClockSpectra.SingletonDyadic

/-!
# Identity and suffix tests with two copies in the same stripe

The inactive stripe has positive weight. Consequently the source has
displacement half-difference of absolute value greater than one. This
excludes a nonzero suffix and forces the source count of every identity
to be even. The odd part of the length obstruction is sharp thanks to
the dyadic negative-shift construction.
-/
namespace ClockSpectra.Singleton
open Same Opposite
variable {α : Type} {P : Table α} {X B C : α} {k : Nat} {b : Shape} {w : List α}

structure Together (P : Table α) (X B C : α) (k : Nat) (b : Shape) : Prop extends
    Base P X B C k where
  twin : Twin P C (P X) b
  posv : 0 < b.v
  posx : 0 < (P X).length

theorem Twin.fork (hw : Twin P C w b) (h : Base P X B C k) (x : Bool) (p : Mask) :
    op P true w (prepend x p) = prepend (x ^^ parity w)
      ((if x = b.z then
       T b.l ⋆ op P true (core P C w b.m) ⋆ T b.u
       else T b.v) p) := by
  rw [op_step,hw]
  split
  · rw [wrap,op_append,op_append,h.Ts,h.Ts]
  · rw [h.Ts]

theorem Twin.lower_grade (hw : Twin P C w b) (h : Base P X B C k)
    (hd : b.d (parity w) ≠ 0) :
    Grade (op P true (core P C w b.m)) (-((b.size+b.l+b.u+b.v : Nat):Int)) := by
  suffices ∀ t, (b.d (parity w)).natAbs ≤ t →
      Grade (op P true (core P C w b.m)) (-((b.size+b.l+b.u+b.v : Nat):Int)) from
    this _ (Nat.le_refl _)
  intro t
  induction t generalizing b w with
  | zero => intro;omega
  | succ t ih =>
    intro ht
    cases he : digit (b.d (parity w)) with
    | true =>
      rw [(hw.last h he).shift h]
      exact (Grade.unit _).reindex (by unfold Shape.size J;omega)
    | false =>
      have hpar : parity (core P C w b.m) = parity w := by
        rw [h.core_parity]
        rw [b.gap_parity] at he
        exact (by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ he
      have hy := next_d _ _ he
      have hs := next_size b (parity w)
      let F := op P true (core P C w b.m)
      let s := Singleton.next b (parity w)
      let G := op P true (core P C (core P C w b.m) s.m)
      have hg := ih (hw.next h he) (by rw [hpar];omega) (by rw [hpar];omega)
      have sec := (hw.next h he).fork h
      have heavy := (hg.left s.l).right s.u
      change Grade F _
      have size : s.size = b.size+b.l+b.u+b.v := by
        change b.m + s.size = 2*b.size at hs
        unfold Shape.size at hs ⊢;omega
      have val : Grade (T s.l ⋆ G ⋆ T s.u) (-((s.size+s.v : Nat):Int)) :=
        heavy.reindex (by unfold s;omega)
      change ∀ x p, F (prepend x p) = prepend (x ^^ _) ((if x = s.z then
        T s.l ⋆ G ⋆ T s.u else T s.v) p) at sec
      rw [← size]
      cases hz : s.z
      · have sh : Sections F (parity (core P C w b.m)) (T s.l ⋆ G ⋆ T s.u) (T s.v) :=
          fun x p => by rw [sec,hz];cases x <;> rfl
        exact (Grade.node sh val (.unit _)).reindex (by omega)
      · have sh : Sections F (parity (core P C w b.m)) (T s.v) (T s.l ⋆ G ⋆ T s.u) :=
          fun x p => by rw [sec,hz];cases x <;> rfl
        exact (Grade.node sh (.unit _) val).reindex (by omega)


theorem Together.stats (h : Together P X B C k b) (hd : b.d (parity (P X)) ≠ 0) :
    Grade (op P true (P X)) (-(b.size:Int)) ∧
    ∃ d : Int, 1 < d.natAbs ∧ D (op P true (P X)) (parity (P X)) d := by
  let G := op P true (core P C (P X) b.m)
  let f := op P true (P X)
  have hg := h.twin.lower_grade h.toBase hd
  have hv := h.posv
  have hv' : b.v ≤ b.size := by unfold Shape.size;omega
  have val : Grade (T b.l ⋆ G ⋆ T b.u) (-((b.size+b.v : Nat):Int)) :=
    ((hg.left b.l).right b.u).reindex (by omega)
  have sec := h.twin.fork h.toBase
  have hr : (parity (P X)).toNat ≤ 1 := by cases parity (P X) <;> decide
  cases hz : b.z
  · have sh : Sections f (parity (P X)) (T b.l ⋆ G ⋆ T b.u) (T b.v) :=
      fun x p => by rw [show f = op P true (P X) from rfl,sec,hz];cases x <;> rfl
    refine ⟨(Grade.node sh val (.unit _)).reindex (by omega),_,?_,_,_,_,_,sh,val,.unit _,rfl⟩
    omega
  · have sh : Sections f (parity (P X)) (T b.v) (T b.l ⋆ G ⋆ T b.u) :=
      fun x p => by rw [show f = op P true (P X) from rfl,sec,hz];cases x <;> rfl
    refine ⟨(Grade.node sh (.unit _) val).reindex (by omega),_,?_,_,_,_,_,sh,.unit _,val,rfl⟩
    omega

theorem Together.zero (h : Together P X B C k b) (hd : b.d (parity (P X)) = 0)
    (hn : nonzero P) : False := by
  obtain ⟨N,hN⟩ := h.toBase.source_bounded hn
  have descend (u : List α) (c : Shape) (hc : Twin P C u c)
      (bu : ∀ xs, (run P u xs).length ≤ N) :
      ∀ xs, (run P (core P C u c.m) xs).length ≤ N := by
    intro xs
    obtain ⟨ys,hy⟩ := feed_surjective P (shifts P C c.l) xs
    have hh := bu ((true ^^ c.z)::ys)
    rw [run,hc,ite_eq_left_iff.mpr (by simp),wrap,run_append,run_append,hy,
        List.length_append,List.length_append] at hh
    omega
  have grow (t : Nat) : ∃ (u : List α) (c : Shape), t < u.length ∧ Twin P C u c ∧
      c.d (parity u) = 0 ∧ ∀ xs, (run P u xs).length ≤ N := by
    induction t with
    | zero => exact ⟨_,_,h.posx,h.twin,hd,hN⟩
    | succ t ih =>
      obtain ⟨u,c,hu,hc,hd',bu⟩ := ih
      have he : digit (c.d (parity u)) = false := by rw [hd'];rfl
      have hpar : parity (core P C u c.m) = parity u := by
        rw [h.toBase.core_parity]
        rw [c.gap_parity] at he
        exact (by decide : ∀ x y : Bool, (x ^^ y) = false → x = y) _ _ he
      refine ⟨_,_,?_,hc.next h.toBase he,?_,descend u c hc bu⟩
      · simp [core];omega
      · rw [hpar];have := next_d _ _ he;omega
  obtain ⟨u,_,hu,_,_,bu⟩ := grow N
  exact Nat.not_le.mpr hu (bu [])


private theorem token_stats (h : Together P X B C k b) {d : Int}
    (hx : D (op P true (P X)) (parity (P X)) d) (w : List α) :
    ∃ (n : Int) (r : Bool), D (op P true (w.flatMap P)) r (n*d) ∧
      (k%2 = 1 → ((w.length : Int)-r.toNat-n*(1-(parity (P X)).toNat))%2=0) := by
  induction w with
  | nil => exact ⟨0,digit 0,by simpa using D.unit 0,by simp [digit]⟩
  | cons a w ih =>
    obtain ⟨n,r,hd,hn⟩ := ih
    rw [List.length_cons,List.flatMap_cons,op_append]
    rcases h.cover a with rfl|rfl|rfl
    · refine ⟨1 + sign (parity (P a)) n,_,(hx.comp hd).reindex ?_,?_⟩
      · cases parity (P a) <;> simp [sign] <;> grind
      · intro hk
        have he := hn hk
        cases hr : parity (P a) <;> simp [hr] at he <;> cases r <;> simp [sign] at * <;> omega
    · rw [h.toBase.TB]
      refine ⟨sign (digit k) n,_,((D.unit _).comp hd).reindex ?_,?_⟩
      · cases digit k <;> simp [sign] <;> grind
      · intro hk
        have he := hn hk
        have hh : digit k = true := by simp [digit];omega
        rw [hh]
        cases hr : parity (P X) <;> simp [hr] at he <;> cases r <;> simp [sign] at * <;> omega
    · rw [h.toBase.TC]
      refine ⟨-n,_,((D.unit _).comp hd).reindex ?_,?_⟩
      · simp [sign,digit];grind
      · intro hk
        have he := hn hk
        cases hr : parity (P X) <;> simp [hr] at he <;> cases r <;> simp [digit] at * <;> omega

private theorem token_consequence (h : Together P X B C k b) (hd : b.d (parity (P X)) ≠ 0)
    {m : Mask} {n : Nat} (ht : TokenLength P m n) :
    m 0 = false ∧ (k%2 = 1 → 2 ∣ n) := by
  obtain ⟨d,hl,hx⟩ := (h.stats hd).2
  obtain ⟨w,rfl,hw⟩ := ht
  obtain ⟨a,r,ha,hn⟩ := token_stats h hx w
  have eq := ha.translated (token_op hw)
  obtain ⟨_,_,_,_,hs,_⟩ := ha
  have hr := (hs.xorMode (token_op hw)).1
  have ht' : m 0 = false := by
    cases e : m 0
    · rfl
    · rw [e] at eq
      have h1 : a*d = 1 := eq
      have hh := congrArg Int.natAbs h1
      rw [Int.natAbs_mul] at hh
      have := Nat.eq_one_of_mul_eq_one_right (show a.natAbs*d.natAbs = 1 from hh)
      have := Nat.eq_one_of_mul_eq_one_left (show a.natAbs*d.natAbs = 1 from hh)
      omega
  refine ⟨ht',fun hk => ?_⟩
  rw [ht'] at eq
  have hz := (Int.mul_eq_zero.mp eq).resolve_right (by omega)
  specialize hn hk
  rw [hr,ht',hz] at hn
  simp at hn
  omega


def twinClass (r : Bool) (b : Shape) (k : Nat) :=
  if b.d r ≠ 0 ∧ k%2 = 0 ∧ Nat.gcd (b.size+1) (k-1) = 1 then Label.II else Label.I

theorem Together.classify (h : Together P X B C k b) :
    HasClass P (twinClass (parity (P X)) b k) := by
  unfold twinClass
  split
  next cond =>
    obtain ⟨hd,he,hg⟩ := cond
    have hs : 0 < b.size := by unfold Shape.size;have := h.posv;omega
    have neg := h.twin.negative h.toBase (built_one _ _) hs hd
    apply yes_class (h.toBase.dyadic hg he neg)
    intro m n ht
    funext i
    induction i generalizing m n with
    | zero => exact (token_consequence h hd ht).1
    | succ i ih =>
      obtain ⟨w,_,hw⟩ := ht
      have hw' := realizes_step hw false
      rw [sweep_stripe] at hw'
      exact ih (shift m) _ ⟨_,rfl,hw'⟩
  next bad =>
    apply no_class
    intro hn
    have hd : b.d (parity (P X)) ≠ 0 := fun z => h.zero z hn
    have hg := h.toBase.gcd_necessary (h.stats hd).1 hn
    have hk : k%2 = 1 := by omega
    have he := ((nonzero_iff_gcd_one P).mp hn).2 2 (fun n ht => (token_consequence h hd ht).2 hk)
    omega

end ClockSpectra.Singleton
