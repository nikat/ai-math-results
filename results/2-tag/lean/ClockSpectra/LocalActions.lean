import ClockSpectra.BoundedPowers

/-! # Programming arbitrary actions under a quadratic section law

An action on three input bits gives the first flip and both two-bit
section signatures. These data determine the entire action. The two
signatures can be prescribed independently as soon as the bounded
alphabet is nonempty.
-/
namespace ClockSpectra.SectionLaw
variable {α : Type} {P : Table α} {r s t : Bool} {u v : List α}

abbrev Action := Bool × Bits × Bits

def action (P : Table α) (w : List α) : Action :=
  (parity w,sig P (sweep P false w),sig P (sweep P true w))

/-- The action code is exactly what is seen at depth three. -/
theorem read_action (P : Table α) (u v : List α) :
    action P u = action P v ↔ ∀ x y z, feed P u [x,y,z] = feed P v [x,y,z] := by
  have child (w : List α) (y : Bool) :
      parity (sweep P y w) = (second P w ^^ (y && shear P w)) := by
    cases y <;> simp [second,shear]
  constructor
  · intro h x y z
    obtain ⟨root,lo,hi⟩ := (show parity u = parity v ∧
        sig P (sweep P false u) = sig P (sweep P false v) ∧
        sig P (sweep P true u) = sig P (sweep P true v) by
          simpa only [action,Prod.mk.injEq] using h)
    have sub : sig P (sweep P x u) = sig P (sweep P x v) := by cases x; exact lo; exact hi
    simp only [sig,Prod.mk.injEq] at sub
    simp only [feed,root,sub.1]
    rw [child _ y,child (sweep P x v) y,sub.2.1,sub.2.2]
  · intro h
    have see (x y) : parity u = parity v ∧ parity (sweep P x u) = parity (sweep P x v) ∧
        parity (sweep P y (sweep P x u)) = parity (sweep P y (sweep P x v)) := by
      simpa [feed] using h x y false
    have sub (x) : sig P (sweep P x u) = sig P (sweep P x v) := by
      simp only [sig,shear,second,(see x false).2.1,(see x false).2.2,(see x true).2.2]
    exact Prod.ext (see false false).1 (Prod.ext (sub false) (sub true))

theorem unique_action (g : SectionLaw P r s t) (u v : List α) :
    action P u = action P v ↔ feed P u = feed P v := by
  constructor
  · intro h
    simp only [action,Prod.mk.injEq] at h
    funext xs
    cases xs with
    | nil => rfl
    | cons x xs =>
      have e : sig P (sweep P x u) = sig P (sweep P x v) := by
        cases x; exact h.2.1; exact h.2.2
      rw [sweep_stripe,sweep_stripe] at e
      rw [feed,feed,h.1,sweep_stripe,sweep_stripe,g.token_action e]
  · exact fun eq => (read_action P u v).mpr fun _ _ _ => congrFun eq _

def ActionLength (P : Table α) (z : Action) (n : Nat) :=
  ∃ w, w.length = n ∧ Bounded P w ∧ action P w = z

/-- The two stripes may request different signatures. -/
theorem action_length_iff (P : Table α) (a : Bool) (x y : Bits) (n : Nat) :
    ActionLength P (a,x,y) n ↔ ∃ j, n = 2*j+a.toNat ∧
      Available P (j+a.toNat) x ∧ Available P j y := by
  constructor
  · rintro ⟨w,rfl,hb,e⟩
    simp only [action,Prod.mk.injEq] at e
    obtain ⟨hp,rfl,rfl⟩ := e
    have odd := (stripe_lengths w).1
    have even : (stripe false w).length = w.length/2 + a.toNat := by
      rw [(stripe_lengths w).2]
      cases a <;> simp [parity] at hp ⊢ <;> omega
    refine ⟨w.length/2,?_,⟨stripe false w,even,?_,?_⟩,⟨stripe true w,odd,?_,?_⟩⟩
    · cases a <;> simp [parity] at hp ⊢ <;> omega
    · rw [← sweep_stripe]; exact bounded_run hb [false]
    · rw [← sweep_stripe]
    · rw [← sweep_stripe]; exact bounded_run hb [true]
    · rw [← sweep_stripe]
  · rintro ⟨j,rfl,⟨u,hu,bu,rfl⟩,⟨v,hv,bv,rfl⟩⟩
    obtain ⟨w,h₀,h₁,len⟩ := interleave_stripes a u v (by omega)
    have hp : parity w = a := by cases a <;> simp [parity,len] <;> omega
    refine ⟨w,by omega,?_,by simp only [action,hp,sweep_stripe,h₀,h₁]⟩
    obtain ⟨l,hl⟩ := bu
    obtain ⟨k,hk⟩ := bv
    refine ⟨w.length+l+k,?_⟩
    rintro (_|⟨x,xs⟩)
    · simp [run]; omega
    · specialize hl xs
      specialize hk xs
      cases x <;> simp only [run,sweep_stripe,h₀,h₁] <;> omega

/-- Alphabet-independent costs for every action, including input-dependent ones. -/
theorem program (g : SectionLaw P r s t) (nonempty : ∃ i, Bounded P (P i))
    {x y : Bits} {l k : Nat} (hx : Available P l x) (hy : Available P k y)
    (a : Bool) (j : Nat) (hj : 2 ≤ j)
    (limit : ∀ i, Bounded P (P i) → shear P (P i) = true → 4 ≤ j) :
    ActionLength P (a,x,y) (2*j+a.toNat) := by
  have le := Nat.le_add_right j a.toNat
  exact (action_length_iff ..).mpr ⟨j,rfl,
    g.reprice nonempty hx _ (Nat.le_trans hj le) (fun i h e => Nat.le_trans (limit i h e) le),
    g.reprice nonempty hy _ hj limit⟩

theorem full_actions (g : SectionLaw P r s t) {i} (hi : Bounded P (P i))
    (mark : shear P (P i) = true) (z : Action) :
    ActionLength P z (8+z.1.toNat) := by
  have all := g.marked hi mark (Nat.le_refl 4)
  exact g.program ⟨i,hi⟩ (all z.2.1) (all z.2.2) z.1 4 (by decide) (fun _ _ _ => Nat.le_refl _)

end ClockSpectra.SectionLaw
