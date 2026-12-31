import ClockSpectra.Maximal

/-! The alternating suffix keeps all three letters reachable below every
    descendant of a witness. The same weights as for the primitive quadratic
    now force every marked row to have odd length. -/
namespace ClockSpectra.Maximal
open Primitive SectionLaw
variable {P : Table Letters} {t : Bool}

theorem saturated (hf : FullProjection P) (law : SectionLaw P true false t) (i : Letters) :
    mass (cost P) (P i) = 2 * cost P i := by
  obtain ⟨w,hb,reach⟩ := recurrent_support hf law.recurs
  exact mass_rigidity hb reach (cost P) (Or.inl (fun j => (balance law j).1)) i

private theorem even_product {u : List Letters} {k : Bool}
    (h : ∀ j ∈ u, parity (P j) = false ∧ second P (P j) = (k && shear P (P j))) :
    parity (u.flatMap P) = false ∧ second P (u.flatMap P) = (k && shear P (u.flatMap P)) := by
  induction u with
  | nil => simp [second,shear,sweep]
  | cons i u ih =>
    rw [List.forall_mem_cons] at h
    obtain ⟨h₁,h₂⟩ := ih h.2
    simp [h.1.1,h.1.2,h₁,h₂,second_mul,shear_append,parity_append,Bool.and_xor_distrib_left]

theorem marks_odd (hf : FullProjection P) (law : SectionLaw P true false t) :
    MarksOdd P := by
  intro i hi
  apply (by decide : ∀ x : Bool, (x = false → False) → x = true) _
  intro even
  have eq := saturated hf law
  have bit (j) : shear P (P j) = true → parity (P j) = t :=
    ((balance law j).2 (eq j)).1
  have hz : t = false := (bit i hi).symm.trans even
  have lab : label P i = (false,true) := by simp [label,tag,hi]
  have act := successor (C := fun _ => True) law (fun _ _ _ _ => trivial) (fun j _ => eq j)
    (i := i) trivial (by rw [lab]; decide) _ (Or.inr rfl)
  -- The active stripe uses one unmarked letter, and the other has mass zero.
  -- Equal stripe lengths force a zero-weight letter.
  have zero : ∃ j, label P j = (false,false) := by
    apply Classical.byContradiction
    intro none
    have len := act.2 (congrArg Prod.snd lab) (fun j _ h => none ⟨j,h⟩)
    have null := ((balance law i).2 (eq i)).2 (second P (P i))
    simp [child_sig law,target,hi,hz,even,charge,fee] at null
    have empty : (stripe (second P (P i)) (P i)).length = 0 := by
      cases e : stripe (second P (P i)) (P i) with
      | nil => rfl
      | cons j u =>
        rw [e,mass_cons] at null
        exact (none ⟨j,(zero_iff P j).mp (by omega)⟩).elim
    have := stripe_lengths (P i)
    simp [parity] at even
    cases hc : second P (P i) <;> simp only [hc,Bool.not_true,Bool.not_false] at len empty <;> omega
  obtain ⟨e,he⟩ := zero
  have id : parity (P e) = false ∧ shear P (P e) = false ∧ second P (P e) = false :=
    (by decide : ∀ a b c : Bool, tag a b c = (false,false) →
      a = false ∧ b = false ∧ c = false) _ _ _ he
  -- The token 10 needs a stripe of pair 01. Its only possible factors
  -- are the identity and copies of the same even mark.
  obtain ⟨j,_,hj⟩ := act.1
  rw [lab] at hj
  have child : Flat.sig P (sweep P false (P j)) = (false,true) := by
    rw [child_sig law]
    exact (by decide : ∀ a b c t : Bool, tag a b c = (true,false) →
      target false a b c t false = (false,true)) _ _ _ _ hj
  have m := ((balance law j).2 (eq j)).2 false
  rw [child] at m
  have flat := law.flat j false
  rw [sweep_stripe] at child flat
  have hs := @sig_injective P hf ⟨i,hi⟩
  have only (k) (hk : k ∈ stripe false (P j)) :
      parity (P k) = false ∧ second P (P k) = (second P (P i) && shear P (P k)) := by
    have root : parity (P k) = false := by
      by_cases hp : 0 < cost P k
      · have l := (stripe_label (P := P) (u := stripe false (P j)) m (fun u _ => bit u)
          flat (by rw [child]; decide) hk hp).1.trans child
        exact (by decide : ∀ a b c : Bool, tag a b c = (false,true) →
          (b = true → a = false) → a = false) _ _ _ l (fun h => (bit k h).trans hz)
      · exact (by decide : ∀ a b c : Bool, ¬0 < fee a b c → a = false) _ _ _ hp
    refine ⟨root,?_⟩
    cases b : shear P (P k)
    · have h : k = e := hs (root.trans id.1.symm) (b.trans id.2.1.symm)
      simp [h,id.2.2]
    · have h : k = i := hs (root.trans even.symm) (b.trans hi.symm)
      simp [h]
  have contradiction := (even_product only).2
  rw [flat,Bool.and_false] at contradiction
  exact Bool.false_ne_true (contradiction.symm.trans (congrArg Prod.snd child))

/-- A length-six block for even first bit and a length-seven block for odd.
    All longer lengths of matching parity are covered by Maximal.all_long. -/
theorem seven (hc : HasClass P .VII) {m : Mask} (hm : spectrum P m) :
    ∃ n, n ≤ 7 ∧ Minimum (ProgramLength P m) n := by
  obtain ⟨sep,hb,t,g⟩ := (class_iff (r := true) (s := false) P rfl).mp hc
  have hf := (full_iff P).mpr ⟨sep,hb,true,false,t,g,rfl⟩
  have short := three sep (marks_odd hf g) (m 1) (m 2)
  have h : ProgramLength P (prepend (m 0) (shift m)) (2*3+(m 0).toNat) := by
    refine (length_iff g hb _ _ _).mpr ⟨g.recurs m hm,3,rfl,short,?_⟩
    cases m 0
    · exact short
    · exact four sep _ _ _ (Or.inl rfl)
  rw [show prepend (m 0) (shift m) = m by funext i; cases i <;> rfl] at h
  obtain ⟨n,hn⟩ := minimum_exists ⟨_,h⟩
  exact ⟨n,Nat.le_trans (hn.2 _ h) (by cases m 0 <;> decide),hn⟩

end ClockSpectra.Maximal
