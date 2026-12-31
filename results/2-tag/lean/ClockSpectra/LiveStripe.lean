import ClockSpectra.Primitive

/-! A common description of the stripes at equality for the two invertible
    quadratic laws. The filter removes only zero-weight indices. -/
namespace ClockSpectra.Primitive
variable {α : Type} {P : Table α} {s t : Bool}

def live (P : Table α) (u : List α) := u.filter fun i => cost P i != 0

theorem live_as_filter [DecidableEq α] {E : α}
    (h : ∀ i, label P i = (false,false) ↔ i = E) (u : List α) :
    live P u = u.filter (· != E) := by
  apply congrArg (fun f => List.filter f u)
  funext i
  exact Bool.eq_iff_iff.mpr (by simp [zero_iff,h])

theorem live_all (h : ∀ i, label P i ≠ (false,false)) (u : List α) : live P u = u :=
  List.filter_eq_self.mpr (fun i _ => bne_iff_ne.mpr (fun e => h i ((zero_iff P i).mp e)))

theorem live_mass (P : Table α) (u : List α) : mass (cost P) (live P u) = mass (cost P) u := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    by_cases h : cost P i = 0
    · simp [live,h] at ih ⊢; exact ih
    · simp [live,h] at ih ⊢; exact ih

/-- Positive entries of a stripe of total weight at most two.
    The alternatives include the ordered pair of marks as actual letters. -/
theorem live_stripe (g : SectionLaw P true s t)
    (eq : ∀ i, mass (cost P) (P i) = 2 * cost P i) (i : α) (x : Bool) :
    let d := Flat.sig P (sweep P x (P i))
    let v := live P (stripe x (P i))
    (d = (false,false) ∧ v = []) ∨
    (d ≠ (false,false) ∧ ∃ j, label P j = d ∧ shear P (P j) = false ∧ v = [j]) ∨
    (d = (false,true) ∧ ∃ j k, shear P (P j) = true ∧ shear P (P k) = true ∧ v = [j,k]) := by
  let u := stripe x (P i)
  let d := Flat.sig P (sweep P x (P i))
  have mass_u : mass (cost P) u = charge d := ((balance g i).2 (eq i)).2 x
  have hm := (live_mass P u).trans mass_u
  have pos (j) (hj : j ∈ live P u) : 0 < cost P j :=
    Nat.pos_of_ne_zero (bne_iff_ne.mp (List.mem_filter.mp hj).2)
  have labels (hn : d ≠ (false,false)) (j) (hj : j ∈ live P u) : label P j = d := by
    have h₂ : charge d = 2 := (by decide : ∀ a b : Bool,
      (a,b) ≠ (false,false) → charge (a,b) = 2) d.1 d.2 hn
    have hb := g.flat i x
    unfold d at hn ⊢
    rw [sweep_stripe] at hb hn ⊢
    exact (stripe_label (P := P) (mass_u.trans h₂) (fun k _ => ((balance g k).2 (eq k)).1)
      hb hn (List.mem_filter.mp hj).1 (pos j hj)).1
  have light (j) : cost P j = 1 ↔ shear P (P j) = true :=
    (by decide : ∀ a b c, fee a b c = 1 ↔ b = true) _ _ _
  dsimp only
  change (d = _ ∧ live P u = _) ∨ (d ≠ (false,false) ∧ ∃ j, label P j = d ∧ _ ∧ live P u = [j]) ∨
    (d = _ ∧ ∃ j k, _ ∧ _ ∧ live P u = [j,k])
  generalize live P u = v at hm pos labels ⊢
  cases v with
  | nil =>
    exact Or.inl ⟨(by decide : ∀ a b : Bool, 0 = charge (a,b) →
      (a,b) = (false,false)) _ _ hm,rfl⟩
  | cons j v =>
    have hj := pos j (by simp)
    rw [mass_cons] at hm
    have facts : d ≠ (false,false) ∧ charge d = 2 := by
      exact (by decide : ∀ a b : Bool, 0 < charge (a,b) →
        (a,b) ≠ (false,false) ∧ charge (a,b) = 2) d.1 d.2 (show 0 < charge d by omega)
    have lab := labels facts.1 j (by simp)
    cases v with
    | nil =>
      rw [mass_nil] at hm
      exact Or.inr (Or.inl ⟨facts.1,j,lab,Bool.eq_false_iff.mpr
        (fun e => by have := (light j).mpr e; omega),rfl⟩)
    | cons k v =>
      have hk := pos k (by simp)
      rw [mass_cons] at hm
      have bj := (light j).mp (by omega)
      have bk := (light k).mp (by omega)
      have empty : v = [] := by
        cases v with
        | nil => rfl
        | cons l v =>
          have := pos l (by simp)
          rw [mass_cons] at hm
          omega
      exact Or.inr (Or.inr ⟨by simpa [label,tag,bj] using lab.symm,j,k,bj,bk,by rw [empty]⟩)

end ClockSpectra.Primitive
