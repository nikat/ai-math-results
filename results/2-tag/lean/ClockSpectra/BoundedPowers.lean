import ClockSpectra.Maximal

/-!
# Short programs under any quadratic section law

Keep just the bounded tokens. An odd identity prevents any additive bit
from being constantly one on them. In a binary plane every attainable
sum is then a sum of two generators. This proves a length bound independent
of the number of letters. The marked case uses the same two lifts as in
the three-letter test.
-/
namespace ClockSpectra.SectionLaw
variable {α : Type} {P : Table α} {r s t : Bool} {m n : Nat} {p q : Bits}

def Available (P : Table α) (n : Nat) (q : Bits) :=
  ∃ w : List α, w.length = n ∧ Bounded P (w.flatMap P) ∧ sig P (w.flatMap P) = q

theorem Available.one {i : α} (h : Bounded P (P i)) : Available P 1 (sig P (P i)) :=
  ⟨[i],rfl,by simpa using h,by simp⟩

theorem Available.prod (h : Available P n p) (k : Available P m q) :
    Available P (n+m) (mul p q) := by
  obtain ⟨u,rfl,hu,rfl⟩ := h
  obtain ⟨v,rfl,hv,rfl⟩ := k
  refine ⟨u++v,List.length_append,by rw [List.flatMap_append]; exact bounded_append.mpr ⟨hu,hv⟩,?_⟩
  simp only [List.flatMap_append,sig,mul,parity_append,shear_append,Primitive.second_mul]

private theorem of_length {u} (h : TokenLength P u n) : Available P n (u 0,false,u 1) := by
  obtain ⟨w,hw,hb,ht⟩ := h
  exact ⟨w,hw,hb,Prod.ext (ht []) (Prod.ext (shear_translates ht) (ht [false]))⟩

theorem available_iff (g : SectionLaw P r s t) (u : Mask) (n : Nat) :
    TokenLength P u n ↔ Follows r s u ∧ Available P n (u 0,false,u 1) := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := (suffix_member_iff P u).mpr ⟨n,h⟩
    exact ⟨g.recurs m hm,of_length h⟩
  · rintro ⟨follow,w,hw,hb,h⟩
    simp only [sig,Prod.mk.injEq] at h
    exact ⟨w,hw,hb,g.translation follow h.2.1 h.1 h.2.2⟩

private abbrev Good (P : Table α) (i) := Bounded P (P i)
private abbrev token (P : Table α) (i) := sig P (P i)
private def Varies (P : Table α) (f : Bits → Bool) :=
  ∀ c, ¬ ∀ i, Good P i → f (token P i) = c

/-- An additive bit that is one on some bounded product varies on the generators. -/
private theorem varies (hp : spectrum P pulse) (f : Bits → Bool)
    (hz : f (false,false,false) = false)
    (add : ∀ (q : Bits) i, Good P i → f (mul q (token P i)) = (f q ^^ f (token P i)))
    {n q} (h : Available P n q) (pos : f q = true) : Varies P f := by
  intro c hc
  have eval {n q} (a : Available P n q) : f q = (c && decide (n % 2 = 1)) := by
    obtain ⟨w,rfl,hb,rfl⟩ := a
    suffices ∀ u : List α, Bounded P (u.reverse.flatMap P) →
        f (sig P (u.reverse.flatMap P)) = (c && parity u.reverse) by
      simpa [parity] using this w.reverse (by simpa using hb)
    intro u
    induction u with
    | nil => intro _; simpa [sig,parity,shear,second,sweep] using hz
    | cons i u ih =>
      rw [List.reverse_cons,List.flatMap_append,List.flatMap_singleton,parity_append,bounded_append]
      rintro ⟨hu,hi⟩
      have prod : sig P (u.reverse.flatMap P ++ P i) =
          mul (sig P (u.reverse.flatMap P)) (token P i) := by
        simp [sig,mul,token,parity_append,shear_append,Primitive.second_mul]
      rw [prod,add _ i hi,ih hu,hc i hi,Bool.and_xor_distrib_left]
      simp [parity]
  obtain ⟨j,x,y⟩ := (pulse_iff_consecutive P).mp hp
  cases c
  · simp [eval h] at pos
  · have a := (eval (of_length x)).symm.trans hz
    have b := (eval (of_length y)).symm.trans hz
    simp at a b
    omega

/-- If y cannot change with x fixed, the binary function y(x) is constant
or differs from x by a constant. -/
private theorem gap (x y : Bits → Bool) (hy : Varies P y)
    (hz : Varies P (fun z => x z ^^ y z)) :
    ∃ i j, Good P i ∧ Good P j ∧ x (token P i) = x (token P j) ∧
      y (token P i) ≠ y (token P j) := by
  apply Classical.byContradiction
  intro bad
  have same {i j} (hi : Good P i) (hj : Good P j) (h : x (token P i) = x (token P j)) :
      y (token P i) = y (token P j) :=
    Classical.byContradiction fun ne => bad ⟨i,j,hi,hj,h,ne⟩
  have pick (c) : ∃ i, Good P i ∧ y (token P i) ≠ c := by
    apply Classical.byContradiction
    exact fun h => hy c fun i hi => Classical.byContradiction fun e => h ⟨i,hi,e⟩
  obtain ⟨i,hi,yi⟩ := pick true
  obtain ⟨j,hj,yj⟩ := pick false
  apply hz (x (token P i) ^^ y (token P i))
  intro k hk
  exact (by decide : ∀ a b c d e f : Bool, b ≠ true → d ≠ false →
    (a = c → b = d) → (a = e → b = f) → (c = e → d = f) →
    (e ^^ f) = (a ^^ b)) _ _ _ _ _ _ yi yj (same hi hj) (same hi hk) (same hj hk)

private theorem pair (x y : Bits → Bool) (nonempty : ∃ i, Good P i) (a b : Bool)
    (vx : a = true → Varies P x) (vy : b = true → Varies P y)
    (vz : a ≠ b → Varies P (fun z => x z ^^ y z)) :
    ∃ i j, Good P i ∧ Good P j ∧ (x (token P i) ^^ x (token P j)) = a ∧
      (y (token P i) ^^ y (token P j)) = b := by
  cases a <;> cases b
  · obtain ⟨i,h⟩ := nonempty
    exact ⟨i,i,h,h,by simp,by simp⟩
  · obtain ⟨i,j,hi,hj,e,d⟩ := gap x y (vy rfl) (vz (by decide))
    exact ⟨i,j,hi,hj,by simp [e],by simpa using d⟩
  · have h : Varies P (fun z => y z ^^ x z) := by
      simpa only [Bool.xor_comm] using vz (by decide)
    obtain ⟨i,j,hi,hj,e,d⟩ := gap y x (vx rfl) h
    exact ⟨i,j,hi,hj,by simpa using d,by simp [e]⟩
  · have h : Varies P (fun z => x z ^^ y z ^^ y z) := by
      simpa only [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using vx rfl
    obtain ⟨i,j,hi,hj,e,d⟩ := gap (fun z => x z ^^ y z) y (vy rfl) h
    exact ⟨i,j,hi,hj,(by decide : ∀ a b c d : Bool, (a ^^ b) = (c ^^ d) → b ≠ d →
      (a ^^ c) = true) _ _ _ _ e d,by simpa using d⟩

/-- One of the two sections of a mark is an unmarked odd product. -/
private theorem odd_child (g : SectionLaw P r s t) {i} (hi : Good P i)
    (mark : shear P (P i) = true) : ∃ n c, Available P n (true,false,c) := by
  have odd : ∃ x, parity (sweep P x (P i)) = true := by
    unfold shear at mark
    by_cases h : parity (sweep P false (P i)) = true
    · exact ⟨false,h⟩
    · exact ⟨true,by simpa [Bool.eq_false_iff.mpr h] using mark⟩
  obtain ⟨x,hx⟩ := odd
  refine ⟨_,second P (sweep P x (P i)),stripe x (P i),rfl,?_,?_⟩
  · rw [← sweep_stripe]; exact bounded_run hi [x]
  · rw [← sweep_stripe,sig,g.flat,hx]

/-- Any bounded letter suffices for the pulse under the local law. -/
theorem pulse_iff (g : SectionLaw P r s t) :
    spectrum P pulse ↔ ∃ i, Bounded P (P i) := by
  constructor
  · intro hp
    obtain ⟨j,_,w,hw,hb,_⟩ := (pulse_iff_consecutive P).mp hp
    cases w with
    | nil => contradiction
    | cons i w => exact ⟨i,(bounded_append.mp hb).1⟩
  · rintro ⟨i,hi⟩
    have nonzero {a c n} (h : Available P n (a,false,c)) (nz : a = true ∨ c = true) :
        spectrum P pulse := by
      let u := Maximal.continuation r s a c
      have hu : Follows r s u := by intro k; exact Maximal.continuation.eq_3 _ _ _ _ k
      have ha : u 0 = a := Maximal.continuation.eq_1 r s a c
      have hc : u 1 = c := Maximal.continuation.eq_2 r s a c
      have token := (g.available_iff u n).mpr ⟨hu,by rw [ha,hc]; exact h⟩
      obtain ⟨m,hm,e⟩ := (suffix_member_iff P u).mpr ⟨n,token⟩
      rw [← e] at ha hc
      refine spectrum_pulse hm ?_
      rintro rfl
      change false = a at ha
      change false = c at hc
      simp [← ha,← hc] at nz
    by_cases mark : shear P (P i) = true
    · obtain ⟨_,_,h⟩ := g.odd_child hi mark
      exact nonzero h (Or.inl rfl)
    have h := Available.one hi
    rw [sig,Bool.eq_false_iff.mpr mark] at h
    by_cases nz : parity (P i) = true ∨ second P (P i) = true
    · exact nonzero h nz
    rw [not_or] at nz
    rw [Bool.eq_false_iff.mpr nz.1,Bool.eq_false_iff.mpr nz.2] at h
    exact (pulse_iff_consecutive P).mpr ⟨0,identity_length_zero _,
      (g.available_iff _ _).mpr ⟨by simp [Follows,zero],h⟩⟩

/-- There is a bounded unmarked generator. Its square supplies padding by two. -/
theorem translating_token (g : SectionLaw P r s t) (nonempty : ∃ i, Bounded P (P i)) :
    ∃ u, TokenLength P u 1 := by
  have hp := g.pulse_iff.mpr nonempty
  obtain ⟨i,hi,flat⟩ : ∃ i, Good P i ∧ shear P (P i) = false := by
    obtain ⟨i,hi⟩ := nonempty
    cases e : shear P (P i)
    · exact ⟨i,hi,e⟩
    · apply Classical.byContradiction
      intro bad
      apply varies hp (·.2.1) rfl (fun _ _ _ => rfl) (Available.one hi) e true
      intro j hj
      change shear P (P j) = true
      cases h : shear P (P j)
      · exact False.elim (bad ⟨j,hj,h⟩)
      · rfl
  let u := Maximal.continuation r s (parity (P i)) (second P (P i))
  refine ⟨u,(g.available_iff ..).mpr ⟨fun n => Maximal.continuation.eq_3 _ _ _ _ n,?_⟩⟩
  have h := Available.one hi
  rw [sig,flat] at h
  exact h

/-- With a mark the entire group is reached at every length from four on. -/
theorem marked (g : SectionLaw P r s t) {i} (hi : Bounded P (P i))
    (mark : shear P (P i) = true) (hn : 4 ≤ n) : ∀ q, Available P n q := by
  induction hn with
  | refl =>
    have hp := g.pulse_iff.mpr ⟨i,hi⟩
    obtain ⟨m,c,h⟩ := g.odd_child hi mark
    have hits (a b) : ∃ c, Available P 2 (a,b,c) := by
      obtain ⟨i,j,hi,hj,ha,hb⟩ := pair (P := P) (·.1) (·.2.1) ⟨i,hi⟩ a b
        (fun _ => varies hp _ rfl (fun _ _ _ => rfl) h rfl)
        (fun _ => varies hp _ rfl (fun _ _ _ => rfl) (Available.one hi) mark)
        (fun _ => varies hp _ rfl (by
          intro q j _
          simp [mul,Bool.xor_left_comm,Bool.xor_comm]) h rfl)
      exact ⟨_,by simpa only [mul,← show ∀ k, token P k = sig P (P k) from fun _ => rfl,ha,hb]
        using (Available.one hi).prod (Available.one hj)⟩
    rintro ⟨a,b,c⟩
    exact Maximal.two_lifts (A := Available P) Available.prod hits a b c
  | step _ ih =>
    rintro ⟨a,b,c⟩
    let q := token P i
    rw [← Maximal.remove_last a b c q.1 q.2.1 q.2.2]
    exact (ih _).prod (Available.one hi)

private theorem flat_two (hp : spectrum P pulse) (h0 : ∃ i, Good P i)
    (flat : ∀ i, Good P i → shear P (P i) = false) {a c}
    (h : Available P n (a,false,c)) : Available P 2 (a,false,c) := by
  obtain ⟨i,j,hi,hj,ha,hc⟩ := pair (P := P) (·.1) (·.2.2) h0 a c
    (fun e => varies hp _ rfl (fun _ _ _ => rfl) h e)
    (fun e => varies hp _ rfl (by intro q j hj; simp [mul,token,sig,flat j hj]) h e)
    (fun e => varies hp _ rfl (by
      intro q j hj
      simp [mul,token,sig,flat j hj,Bool.xor_left_comm,Bool.xor_comm]) h
        (by simpa using e))
  change (parity (P i) ^^ parity (P j)) = a at ha
  change (second P (P i) ^^ second P (P j)) = c at hc
  simpa [mul,sig,flat i hi,flat j hj,ha,hc] using (Available.one hi).prod (Available.one hj)

/-- Without marks, length two suffices for every attainable signature. -/
theorem unmarked (g : SectionLaw P r s t) (hp : spectrum P pulse)
    (flat : ∀ i, Bounded P (P i) → shear P (P i) = false) {a c}
    (h : Available P n (a,false,c)) (hm : 2 ≤ m) : Available P m (a,false,c) := by
  obtain ⟨i,hi⟩ := g.pulse_iff.mp hp
  induction hm generalizing n a c with
  | refl => exact flat_two hp ⟨i,hi⟩ flat h
  | step _ ih =>
    have ht := Available.one hi
    rw [sig,flat i hi] at ht
    have add := h.prod ht
    simp only [mul,Bool.xor_false,Bool.and_false] at add
    simpa [mul,Bool.xor_assoc] using (ih add).prod ht

/-- The same lengths work for input-dependent actions of bounded tokens. -/
theorem reprice (g : SectionLaw P r s t) (nonempty : ∃ i, Bounded P (P i))
    (h : Available P n q) (k : Nat) (hk : 2 ≤ k)
    (limit : ∀ i, Bounded P (P i) → shear P (P i) = true → 4 ≤ k) :
    Available P k q := by
  by_cases marked : ∃ i, Bounded P (P i) ∧ shear P (P i) = true
  · obtain ⟨i,hi,hm⟩ := marked
    exact g.marked hi hm (limit i hi hm) _
  have flat (i) (hi : Bounded P (P i)) : shear P (P i) = false :=
    Bool.eq_false_iff.mpr (fun e => marked ⟨i,hi,e⟩)
  have zero (w : List α) (hb : Bounded P (w.flatMap P)) : shear P (w.flatMap P) = false := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      obtain ⟨hi,hw⟩ := bounded_append.mp hb
      rw [List.flatMap_cons,shear_append,flat i hi,ih hw]
      rfl
  obtain ⟨w,rfl,hb,rfl⟩ := h
  have avail : Available P w.length (sig P (w.flatMap P)) := ⟨w,rfl,hb,rfl⟩
  rw [sig,zero w hb] at avail ⊢
  exact g.unmarked (g.pulse_iff.mpr nonempty) flat avail hk

/-- As soon as the bounded alphabet is nonempty, all sufficiently long
lengths of the required parity occur. No alphabet size enters the bound. -/
theorem all_long (g : SectionLaw P r s t) (nonempty : ∃ i, Bounded P (P i))
    {u} (h : spectrum P u) (j : Nat) (hj : 2 ≤ j)
    (limit : ∀ i, Bounded P (P i) → shear P (P i) = true → 4 ≤ j) :
    ProgramLength P u (2*j+(u 0).toNat) := by
  have long (k) (hk : j ≤ k) : TokenLength P (shift u) k := by
    apply (g.available_iff _ _).mpr
    refine ⟨g.recurs _ h,?_⟩
    obtain ⟨_,tok⟩ := (suffix_member_iff P (shift u)).mp ⟨u,h,rfl⟩
    exact g.reprice nonempty (of_length tok) k (Nat.le_trans hj hk)
      (fun i hi e => Nat.le_trans (limit i hi e) hk)
  have eq : u = prepend (u 0) (shift u) := by funext k; cases k <;> rfl
  exact (congrArg (fun w => ProgramLength P w (2*j+(u 0).toNat)) eq).mpr
    ((interleaving _ _ _ _).mpr ⟨j,rfl,long _ (Nat.le_refl _),long _ (Nat.le_add_right _ _)⟩)

/-- All realizable masks have a program of at most nine letters. -/
theorem nine (g : SectionLaw P r s t) (u) :
    spectrum P u ↔ ∃ n, n ≤ 9 ∧ ProgramLength P u n := by
  constructor
  · intro h
    by_cases eq : u = zero
    · exact ⟨0,by decide,[],rfl,eq.symm ▸ realizes_nil P⟩
    have ok := g.pulse_iff.mp (spectrum_pulse h eq)
    exact ⟨_,by cases u 0 <;> decide,g.all_long ok h 4 (by decide) (fun _ _ _ => Nat.le_refl _)⟩
  · rintro ⟨n,_,h⟩; exact (spectrum_iff_length _ _).mpr ⟨n,h⟩

/-- Five letters suffice when all bounded tokens are unmarked. -/
theorem five (g : SectionLaw P r s t)
    (flat : ∀ i, Bounded P (P i) → shear P (P i) = false) (u) :
    spectrum P u ↔ ∃ n, n ≤ 5 ∧ ProgramLength P u n := by
  constructor
  · intro h
    by_cases eq : u = zero
    · exact ⟨0,by decide,[],rfl,eq.symm ▸ realizes_nil P⟩
    have ok := g.pulse_iff.mp (spectrum_pulse h eq)
    exact ⟨_,by cases u 0 <;> decide,g.all_long ok h 2 (by decide)
      (by intro i hi e; rw [flat i hi] at e; contradiction)⟩
  · rintro ⟨n,_,h⟩; exact (spectrum_iff_length _ _).mpr ⟨n,h⟩

end ClockSpectra.SectionLaw
