import ClockSpectra.Alternating
import ClockSpectra.LiveStripe

/-!
# Exactly three forms for the alternating suffix space

The letter A carries 10, B carries 01 and may be marked. The remaining
letter E is either an eraser or an unmarked copy of the action of BB.
-/
namespace ClockSpectra.Alternating
open Maximal Primitive
variable {P : Table Letters} {E A B : Letters} {t : Bool}

def trim (E : Letters) (u : List Letters) := u.filter (· != E)

structure Erasing (P : Table Letters) (E A B : Letters) (m z : Bool) : Prop where
  erase : P E = []
  a : parity (P A) = true
  b : parity (P B) = m
  left : ∀ x, trim E (stripe x (P A)) = if m then [B,B] else [B]
  right : ∀ x, trim E (stripe x (P B)) = if !m || (z ^^ x) then [A] else []

def Form (P : Table Letters) :=
  ∃ E A B, (∀ i, i = E ∨ i = A ∨ i = B) ∧
    ((∃ m z, Erasing P E A B m z) ∨ (P E = [A,A] ∧ P A = [B,E,B] ∧ P B = [A]))

private structure Roles (P : Table Letters) (E A B : Letters) : Prop where
  cover : ∀ i, i = E ∨ i = A ∨ i = B
  ae : parity (P E) = false
  be : shear P (P E) = false
  la : label P A = (true,false)
  lb : label P B = (false,true)
  only : ∀ i, shear P (P i) = true → i = B
  quiet : shear P (P B) = false → second P (P E) = false

private theorem bitsA (h : label P A = (true,false)) :
    parity (P A) = true ∧ shear P (P A) = false ∧ second P (P A) = false :=
  (by decide : ∀ a b c : Bool, tag a b c = (true,false) →
    a = true ∧ b = false ∧ c = false) _ _ _ h

/-- Several triples can have label 01. At most one of them can be marked. -/
private theorem names (hf : FullProjection P) (g : SectionLaw P true false t) :
    ∃ E A B, Roles P E A B := by
  have eq := saturated hf g
  have swap (i) (hi : label P i ≠ (false,false)) :
      ∃ j, label P j = ((label P i).2,(label P i).1) := by
    obtain ⟨j,_,hj⟩ := (successor (C := fun _ => True) g (fun _ _ _ _ => trivial)
      (fun j _ => eq j) (i := i) trivial hi _ (Or.inr rfl)).1
    exact ⟨j,by simpa [Flat.update] using hj⟩
  have ab : ∃ A B, label P A = (true,false) ∧ label P B = (false,true) ∧
      ∀ i, shear P (P i) = true → i = B := by
    by_cases m : Marked P
    · obtain ⟨B,hB⟩ := m
      have lb : label P B = (false,true) := by simp [label,tag,hB]
      obtain ⟨A,ha⟩ := swap B (by rw [lb]; decide)
      rw [lb] at ha
      have odd := marks_odd hf g
      exact ⟨A,B,ha,lb,fun i hi => sig_injective hf ⟨B,hB⟩
        ((odd i hi).trans (odd B hB).symm) (hi.trans hB.symm)⟩
    have hz (i) : shear P (P i) = false := Bool.eq_false_iff.mpr (fun h => m ⟨i,h⟩)
    have unequal : ∃ i, parity (P i) ≠ second P (P i) := by
      apply Classical.byContradiction
      intro h
      have e (i) : parity (P i) = second P (P i) :=
        Classical.byContradiction (fun d => h ⟨i,d⟩)
      have hc := second_character ((shear_character P).ext_sweep (zero_character P) hz)
      obtain ⟨_,⟨w,hw⟩,ha,hb⟩ := hf false true
      have x := (parity_character P).ext_sweep hc e false w
      exact Bool.false_ne_true (((hw.2 [false]).trans ha).symm.trans
        (x.trans ((hw.2 [false,false]).trans hb)))
    obtain ⟨i,hi⟩ := unequal
    have cases_i : label P i = (true,false) ∨ label P i = (false,true) := by
      simp only [label,hz]
      exact (by decide : ∀ a c : Bool, a ≠ c →
        tag a false c = (true,false) ∨ tag a false c = (false,true)) _ _ hi
    rcases cases_i with e|e
    · obtain ⟨j,hj⟩ := swap i (by rw [e]; decide)
      rw [e] at hj
      exact ⟨i,j,e,hj,fun k hk => (m ⟨k,hk⟩).elim⟩
    · obtain ⟨j,hj⟩ := swap i (by rw [e]; decide)
      rw [e] at hj
      exact ⟨j,i,hj,e,fun k hk => (m ⟨k,hk⟩).elim⟩
  obtain ⟨A,B,la,lb,only⟩ := ab
  have ne : A ≠ B := by rintro rfl; rw [la] at lb; contradiction
  obtain ⟨E,ea,eb,cover⟩ := (by decide : ∀ A B : Letters, A ≠ B →
    ∃ E, E ≠ A ∧ E ≠ B ∧ ∀ i, i = E ∨ i = A ∨ i = B) A B ne
  have be : shear P (P E) = false := Bool.eq_false_iff.mpr (fun h => eb (only _ h))
  have a := bitsA la
  have quiet (h : shear P (P B) = false) : label P E = (false,false) := by
    apply Classical.byContradiction
    intro hn
    have two (i) : cost P i = 2 := by
      have hz : shear P (P i) = false :=
        Bool.eq_false_iff.mpr (fun e => by rw [only i e,h] at e; contradiction)
      have hp : cost P i ≠ 0 := by
        rw [Ne,zero_iff]
        rcases cover i with rfl | rfl | rfl
        · exact hn
        · rw [la]; decide
        · rw [lb]; decide
      exact (by decide : ∀ a b c, b = false → fee a b c ≠ 0 → fee a b c = 2) _ _ _ hz hp
    have len (w : List Letters) : mass (cost P) w = 2*w.length := by
      induction w with
      | nil => rfl
      | cons i w ih => rw [mass_cons,two,ih,List.length_cons]; omega
    have hlen := eq A
    rw [len,two] at hlen
    have h₂ : (P A).length = 2 := by omega
    have := a.1
    simp [parity,h₂] at this
  refine ⟨E,A,B,cover,?_,be,la,lb,only,fun h => ?_⟩
  · cases h : shear P (P B)
    · exact congrArg Prod.fst (show (parity (P E),second P (P E)) = (false,false)
        by simpa [label,tag,be] using quiet h)
    · exact Bool.eq_false_iff.mpr (fun e => ea (sig_injective hf ⟨B,h⟩
        (e.trans a.1.symm) (be.trans a.2.1.symm)))
  · simpa [label,tag,be] using congrArg Prod.snd (quiet h)

private theorem Roles.e (h : Roles P E A B) : label P E = (false,second P (P E)) := by
  simp [label,tag,h.ae,h.be]

private theorem Roles.zero (h : Roles P E A B) (hz : second P (P E) = false) (i) :
    label P i = (false,false) ↔ i = E := by
  have he := h.e
  rw [hz] at he
  refine ⟨fun e => ?_,by rintro rfl; exact he⟩
  rcases h.cover i with rfl | rfl | rfl
  · rfl
  · rw [h.la] at e; contradiction
  · rw [h.lb] at e; contradiction

private def strip (P : Table Letters) (i : Letters) (x : Bool) := live P (stripe x (P i))

private theorem stripes (hf : FullProjection P) (g : SectionLaw P true false t)
    (h : Roles P E A B) :
    (∀ x, strip P E x = if second P (P E) then [A] else []) ∧
    (∀ x, strip P A x = (if shear P (P B) then [B,B] else [B]) ∨
      (second P (P E) = true ∧ strip P A x = [E])) ∧
    (∀ x, strip P B x =
      if !shear P (P B) || (second P (P B) ^^ x) then [A] else []) := by
  have cases_at := live_stripe g (saturated hf g)
  have single (i x v) (goal : Flat.sig P (sweep P x (P i)) = (v,false)) :
      strip P i x = if v then [A] else [] := by
    have c := cases_at i x
    dsimp only at c
    rw [goal] at c
    rcases c with ⟨e,hv⟩ | ⟨ne,j,hj,_,hv⟩ | ⟨e,_⟩
    · simpa [strip,show v = false from congrArg Prod.fst e] using hv
    · have ht : v = true := by cases v <;> simp_all
      rw [ht] at hj
      have a : j = A := by
        rcases h.cover j with rfl | rfl | rfl
        · rw [h.e] at hj; simp at hj
        · rfl
        · rw [h.lb] at hj; contradiction
      simpa [strip,a,ht] using hv
    · simp at e
  refine ⟨fun x => single E x _ ?_,fun x => ?_,fun x => single B x _ ?_⟩
  · simp [child_sig g,target,h.ae,h.be]
  · have c := cases_at A x
    dsimp only at c
    obtain ⟨a,b,d⟩ := bitsA h.la
    have goal : Flat.sig P (sweep P x (P A)) = (false,true) := by
      simp [child_sig g,target,a,b,d]
    rw [goal] at c
    rcases c with ⟨ne,_⟩|⟨_,j,hj,hb,hv⟩|⟨_,j,k,hj,hk,hv⟩
    · contradiction
    · rcases h.cover j with rfl | rfl | rfl
      · exact Or.inr ⟨congrArg Prod.snd (h.e.symm.trans hj),hv⟩
      · rw [h.la] at hj; contradiction
      · exact Or.inl (by rw [hb]; exact hv)
    · rw [h.only j hj,h.only k hk] at hv
      rw [h.only j hj] at hj
      exact Or.inl (by rw [hj]; exact hv)
  · rw [child_sig g]
    have same := ((balance g B).2 (saturated hf g B)).1
    exact (by decide : ∀ a b c t x : Bool, tag a b c = (false,true) → (b = true → a = t) →
      target false a b c t x = (!b || (c ^^ x),false)) _ _ _ _ _ h.lb same

private theorem gap {w : List Letters} (h : parity w = true) :
    (stripe false w).length = (stripe true w).length + 1 := by
  have := stripe_lengths w
  simp [parity] at h
  omega

private theorem stripe_ext {u v : List Letters}
    (h : stripe false u = stripe false v) (k : stripe true u = stripe true v) : u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [stripe]
  | cons i u ih =>
    cases v with
    | nil => simp [stripe] at h
    | cons j v =>
      simp [stripe] at h k
      rw [h.1,ih k h.2]

/-- If E survived, counting only E would give another one-sided inequality.
    Equality would force both stripes of A to have the same length. -/
private theorem erases (hf : FullProjection P) (g : SectionLaw P true false t)
    (h : Roles P E A B) (hz : second P (P E) = false) : P E = [] := by
  apply Classical.byContradiction
  intro ne
  let q (i : Letters) := if i = E then 1 else 0
  have split (u : List Letters) : mass q u + (trim E u).length = u.length := by
    induction u with
    | nil => rfl
    | cons i u ih =>
      by_cases e : i = E
      · simp [trim,e,q] at ih ⊢; omega
      · simp [trim,e,q] at ih ⊢; omega
  have st := stripes hf g h
  have empty (x) : trim E (stripe x (P E)) = [] := by
    have l := st.1 x
    simpa [strip,live_as_filter (h.zero hz),trim,hz] using l
  have mono (i) : 2*q i ≤ mass q (P i) := by
    by_cases e : i = E
    · rw [e,← stripe_mass]
      have ev := h.ae
      simp [parity] at ev
      have len := List.length_pos_iff.mpr ne
      have a := split (stripe false (P E))
      have b := split (stripe true (P E))
      have := stripe_lengths (P E)
      simp [empty,q] at a b ⊢
      omega
    · simp [q,e]
  obtain ⟨w,hb,reach⟩ := recurrent_support hf g.recurs
  have eq := mass_rigidity hb reach q (Or.inl mono) A
  have a := (bitsA h.la).1
  have notE : A ≠ E := by rintro rfl; rw [h.ae] at a; contradiction
  rw [← stripe_mass] at eq
  simp [q,notE] at eq
  have total (x) : (stripe x (P A)).length =
      (if shear P (P B) then [B,B] else [B]).length := by
    have r := (st.2.1 x).resolve_right (by simp [hz])
    rw [strip,live_as_filter (h.zero hz)] at r
    have len := split (stripe x (P A))
    rw [← r,← len,trim]
    have z : mass q (stripe x (P A)) = 0 := by cases x; exact eq.1; exact eq.2
    rw [z,Nat.zero_add]
  have := gap a
  rw [total,total] at this
  omega

theorem forced (hc : HasClass P .VII) : Form P := by
  obtain ⟨sep,hb,t,g⟩ := (class_iff (r := true) (s := false) P rfl).mp hc
  have hf := (full_iff P).mpr ⟨sep,hb,true,false,t,g,rfl⟩
  obtain ⟨E,A,B,h⟩ := names hf g
  have a := (bitsA h.la).1
  have b : parity (P B) = shear P (P B) := by
    exact (by decide : ∀ a b c : Bool, tag a b c = (false,true) →
      (b = true → a = true) → a = b) _ _ _ h.lb (marks_odd hf g B)
  obtain ⟨strE,strA,strB⟩ := stripes hf g h
  refine ⟨E,A,B,h.cover,?_⟩
  cases hz : second P (P E)
  · left
    refine ⟨_,second P (P B),erases hf g h hz,a,b,fun x => ?_,fun x => ?_⟩
    · simpa [strip,trim,live_as_filter (h.zero hz),hz] using strA x
    · simpa [strip,trim,live_as_filter (h.zero hz)] using strB x
  · right
    have yes : shear P (P B) = true := by
      cases e : shear P (P B)
      · rw [h.quiet e] at hz; contradiction
      · rfl
    have all (i) : label P i ≠ (false,false) := by
      rcases h.cover i with rfl | rfl | rfl
      · rw [h.e,hz]; decide
      · rw [h.la]; decide
      · rw [h.lb]; decide
    simp [strip,live_all all,yes,hz] at strE strA strB
    refine ⟨stripe_ext (strE.1) (strE.2),?_,?_⟩
    · have len := gap a
      rcases strA.1 with x|x <;> rcases strA.2 with y|y <;>
        simp [x,y] at len
      exact stripe_ext x y
    · have len := gap (b.trans yes)
      have x := strB.1
      have y := strB.2
      cases hz' : second P (P B) <;> simp [hz'] at x y
      · simp [x,y] at len
      · exact stripe_ext x y

/-- An actual two-cycle of words, starting at an odd production. -/
def Cycle (P : Table Letters) :=
  ∃ A v, parity (P A) = true ∧ parity v = false ∧
    (∀ x, sweep P x (P A) = v) ∧ ∀ x, sweep P x v = P A

theorem Cycle.sufficient (h : Cycle P) : HasClass P .VII := by
  obtain ⟨A,v,a,b,d,e⟩ := h
  have tok : TokenLength P (Examples.oscillate true false) 1 :=
    ⟨[A],rfl,by simpa using Examples.cycle d e true false a b⟩
  obtain ⟨m,hm,h⟩ := (suffix_member_iff P (Examples.oscillate true false)).mpr ⟨1,tok⟩
  have x : m 1 = true := congrFun h 0
  have y : m 2 = false := congrFun h 1
  have z : m 3 = true := congrFun h 2
  obtain ⟨l,hl,_⟩ := classification_three P
  have yes := (hl m).mp hm
  cases l
  · exact (Bool.false_ne_true ((yes 1).symm.trans x)).elim
  · exact (Bool.false_ne_true ((yes 0).symm.trans x)).elim
  · exact (Bool.false_ne_true ((yes 1).symm.trans z)).elim
  · exact (Bool.false_ne_true (y.symm.trans ((yes 0).trans x))).elim
  · exact (Bool.false_ne_true ((yes 0).symm.trans z)).elim
  · exact (Bool.false_ne_true (y.symm.trans ((yes 0).symm.trans z))).elim
  · exact hl

private theorem trimmed {w : List Letters} (e : P E = []) :
    (trim E w).flatMap P = w.flatMap P := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    by_cases h : i = E <;> simp [trim,h,e] at ih ⊢ <;> exact ih

private theorem Erasing.cycle {m z} (h : Erasing P E A B m z) : Cycle P := by
  let u := if m then P B ++ P B else P B
  have root : parity u = false := by cases hm : m <;> simp [u,parity_append,h.b,hm]
  have start (x) : sweep P x (P A) = u := by
    rw [sweep_stripe,← trimmed h.erase,h.left]
    cases hm : m <;> simp [hm,u]
  have back (x) : sweep P x u = P A := by
    have be (y) : sweep P y (P B) = if !m || (z ^^ y) then P A else [] := by
      rw [sweep_stripe,← trimmed h.erase,h.right]
      split <;> simp
    cases hm : m
    · simp [u,hm,be]
    · simp only [u,hm,ite_true,sweep_append,h.b,be]
      cases z <;> cases x <;> simp
  exact ⟨A,u,h.a,root,start,back⟩

theorem Form.cycle (h : Form P) : Cycle P := by
  obtain ⟨E,A,B,_,⟨_,_,h⟩|⟨he,ha,hb⟩⟩ := h
  · exact h.cycle
  · refine ⟨A,[A,A],by rw [ha]; simp,by simp,?_,?_⟩
    · intro x; cases x <;> simp [ha,hb,he,sweep]
    · intro x; cases x <;> simp [sweep]

/-- All three alternatives including the literal nonerasing rows.
    Quantifying over the three names accounts for every permutation. -/
theorem normal_forms (P : Table Letters) : HasClass P .VII ↔ Form P :=
  ⟨forced,fun h => h.cycle.sufficient⟩

/-- A single production cycling with an even word already characterizes
    the entire class. -/
theorem cycle_iff (P : Table Letters) : HasClass P .VII ↔ Cycle P :=
  ⟨fun h => (forced h).cycle,Cycle.sufficient⟩

end ClockSpectra.Alternating
