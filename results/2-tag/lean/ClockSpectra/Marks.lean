import ClockSpectra.Rigidity
import ClockSpectra.Restricted
import ClockSpectra.Third
import ClockSpectra.Signature

/-!
# Exact multiplicities in the nonzero diagonal branch

A closed subalphabet carrying a mark needs at least three letters.
Indeed the all-ones vector, the parity vector and its image under the
incidence matrix are independent there. We give the binary argument
directly on words. Consequently every letter remains reachable after
every history from a marked production, and mass rigidity applies.
-/

namespace ClockSpectra
variable {α : Type} {P : Table α}

def markWeight (P : Table α) (i : α) : Nat := (shear P (P i)).toNat

/-- Add the masses of both index stripes before applying productions. -/
theorem stripe_mass (q : α → Nat) (w : List α) :
    mass q (stripe false w) + mass q (stripe true w) = mass q w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change mass q (i :: stripe true w) + mass q (stripe false w) = _
    rw [mass_cons,mass_cons,← ih]
    omega

private theorem first_production (P : Table α) (i : α) : sweep P false [i] = P i := by
  simp [sweep]

theorem Diagonal.at_production (hd : Diagonal P) (i : α) (x : Bool) :
    shear P (sweep P x (P i)) = shear P (P i) := by
  simpa only [first_production] using hd false [i] x

private theorem transfer_diagonal (hd : Diagonal P) (i : α) :
    transfer P (shear P) (P i) = false := by
  simp [transfer, hd.at_production]

private theorem transfer_all_marks {w : List α} (h : ∀ i ∈ w, shear P (P i) = true) :
    transfer P (shear P) w = parity w := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hi : transfer P (shear P) [i] = true := by
      rw [transfer, first_production, h i (by simp)]
      rfl
    have ht := ih (fun j hj => h j (by simp [hj]))
    rw [show i :: w = [i] ++ w by rfl,
      (shear_character P).transfer_append, hi, ht, parity_append]
    rfl

private theorem shear_affine {w : List α} (a b : Bool)
    (h : ∀ i ∈ w, parity (P i) = ((a && shear P (P i)) ^^ b)) :
    shear P w = ((a && transfer P (shear P) w) ^^ (b && parity w)) := by
  induction w with
  | nil => cases a <;> cases b <;> rfl
  | cons i w ih =>
    have hi : shear P [i] = parity (P i) := by
      rw [shear, first_production]
      exact Bool.xor_false _
    have gi : transfer P (shear P) [i] = shear P (P i) := by
      rw [transfer, first_production]
      exact Bool.xor_false _
    have ht := ih (fun j hj => h j (by simp [hj]))
    rw [show i :: w = [i] ++ w by rfl, shear_append, hi, h i (by simp), ht,
      (shear_character P).transfer_append, gi, parity_append]
    exact (by decide : ∀ a b x y z : Bool,
      (((a && x) ^^ b) ^^ ((a && y) ^^ (b && z))) =
      ((a && (x ^^ y)) ^^ (b && (true ^^ z)))) _ _ _ _ _

private theorem marked_in_product {u : List α} (h : shear P (u.flatMap P) = true) :
    ∃ i ∈ u, shear P (P i) = true := by
  induction u with
  | nil => exact False.elim (Bool.false_ne_true h)
  | cons i u ih =>
    rw [(shear_character P).flatMap_cons] at h
    cases hi : shear P (P i)
    · obtain ⟨j,hj,hg⟩ := ih (by simpa [hi] using h)
      exact ⟨j,by simp [hj],hg⟩
    · exact ⟨i,by simp,hi⟩

private theorem stripe_subset {i : α} {w : List α} (x : Bool) (h : i ∈ stripe x w) : i ∈ w := by
  induction w generalizing x with
  | nil => simp [stripe] at h
  | cons j w ih =>
    cases x
    · rcases List.mem_cons.mp (show i ∈ j :: stripe true w from h) with hj | hw
      · simp [hj]
      · exact List.mem_cons.mpr (Or.inr (ih true hw))
    · exact List.mem_cons.mpr (Or.inr (ih false h))

private theorem member_mass {q : α → Nat} {i : α} {w : List α} (h : i ∈ w) :
    q i ≤ mass q w := by
  induction w with
  | nil => contradiction
  | cons j w ih =>
    rw [mass_cons]
    rcases List.mem_cons.mp h with rfl | hw
    · omega
    · specialize ih hw; omega

theorem Diagonal.stripe_lower (hd : Diagonal P) (i : α) (x : Bool) :
    markWeight P i ≤ mass (markWeight P) (stripe x (P i)) := by
  cases hi : shear P (P i)
  · simp [markWeight,hi]
  · have hx := (hd.at_production i x).trans hi
    rw [sweep_stripe] at hx
    obtain ⟨j,hj,hb⟩ := marked_in_product hx
    have ht := member_mass (q := markWeight P) hj
    rwa [show markWeight P j = markWeight P i by simp [markWeight,hi,hb]] at ht

private theorem unmarked_exists {P : Table (Fin 3)} (hd : Diagonal P)
    (C : Fin 3 → Prop) (closed : ∀ i, C i → ∀ j ∈ P i, C j)
    (i : Fin 3) (hi : C i) (si : shear P (P i) = true) :
    ∃ j, C j ∧ shear P (P j) = false := by
  apply Classical.byContradiction
  intro hn
  have marked (k) (hk : C k) : shear P (P k) = true := by
    cases h : shear P (P k)
    · exact False.elim (hn ⟨k,hk,h⟩)
    · rfl
  have even (k) (hk : C k) : parity (P k) = false :=
    (transfer_all_marks (P := P) (w := P k)
      (fun j hj => marked j (closed k hk j hj))).symm.trans (transfer_diagonal hd k)
  have h := shear_affine (P := P) (w := P i) false false
    (fun j hj => even j (closed i hi j hj))
  simp [si] at h

/-- Closed proper subalphabets have no marks. -/
private theorem support_full {P : Table (Fin 3)} (hd : Diagonal P)
    (C : Fin 3 → Prop) (closed : ∀ i, C i → ∀ j ∈ P i, C j)
    (i : Fin 3) (hi : C i) (si : shear P (P i) = true) : ∀ k, C k := by
  obtain ⟨j,hj,sj⟩ := unmarked_exists hd C closed i hi si
  intro k
  apply Classical.byContradiction
  intro hk
  have hij : i ≠ j := by rintro rfl; simp [si] at sj
  have hik : i ≠ k := fun h => hk (h ▸ hi)
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have cover (l) (hl : C l) : l = i ∨ l = j := by
    have hlk : l ≠ k := fun h => hk (h ▸ hl)
    omega
  let b := parity (P j)
  let a := parity (P i) ^^ b
  have affine (l) (hl : C l) : parity (P l) = ((a && shear P (P l)) ^^ b) := by
    rcases cover l hl with rfl | rfl
    · simp [a,si]
    · simp [b,sj]
  have relation (l) (hl : C l) : shear P (P l) = (b && parity (P l)) := by
    have h := shear_affine (P := P) (w := P l) a b
      (fun t ht => affine t (closed l hl t ht))
    simpa [transfer_diagonal hd] using h
  have h₁ := relation i hi
  have h₂ := relation j hj
  rw [si] at h₁
  rw [sj] at h₂
  unfold b at h₁ h₂
  exact (by decide : ∀ x y : Bool, true = (x && y) → false = (x && x) → False) _ _ h₁ h₂

private theorem marked_sweeps (hd : Diagonal P) (i : α) (si : shear P (P i) = true)
    (xs : List Bool) (x : Bool) : shear P (sweep P x (run P (P i) xs)) = true := by
  have aux (ys : List Bool) (v : List α) (y : Bool)
      (hv : shear P (sweep P y v) = true) :
      shear P (sweep P x (run P (sweep P y v) ys)) = true := by
    induction ys generalizing v y with
    | nil => exact (hd y v x).trans hv
    | cons z zs ih => exact ih _ z ((hd y v z).trans hv)
  simpa only [first_production] using aux xs [i] false
    (by simpa only [first_production] using si)

private theorem production_occurrence {i j : α} {w : List α}
    (hi : i ∈ w) (hj : j ∈ P i) : ∃ x, j ∈ sweep P x w := by
  induction w with
  | nil => contradiction
  | cons k w ih =>
    rcases List.mem_cons.mp hi with rfl | hw
    · exact ⟨false,List.mem_append.mpr (Or.inl hj)⟩
    · obtain ⟨x,hx⟩ := ih hw
      cases x
      · exact ⟨true,hx⟩
      · exact ⟨false,List.mem_append.mpr (Or.inr hx)⟩

private theorem run_one_more (P : Table α) (w : List α) (xs : List Bool) (x : Bool) :
    run P w (xs ++ [x]) = sweep P x (run P w xs) := by
  induction xs generalizing w with
  | nil => rfl
  | cons y ys ih => exact ih _

/-- Every letter remains reachable below every descendant of a marked production. -/
theorem Diagonal.reaches_all {P : Table (Fin 3)} (hd : Diagonal P) {i : Fin 3}
    (si : shear P (P i) = true) (xs : List Bool) (j : Fin 3) :
    ∃ ys, j ∈ run P (run P (P i) xs) ys := by
  let v := run P (P i) xs
  let C (k) := ∃ ys, k ∈ run P v ys
  have closed : ∀ k, C k → ∀ l ∈ P k, C l := by
    rintro k ⟨ys,hk⟩ l hl
    obtain ⟨x,hx⟩ := production_occurrence hk hl
    exact ⟨ys ++ [x],by rw [run_one_more]; exact hx⟩
  have h := marked_sweeps hd i si xs false
  rw [sweep_stripe] at h
  obtain ⟨k,hk,sk⟩ := marked_in_product h
  exact support_full hd C closed k ⟨[],stripe_subset false hk⟩ sk j

/-- Total marked multiplicity in each row of a bounded ternary table. -/
theorem diagonal_mark_mass {P : Table (Fin 3)} (hf : FullProjection P)
    (hs : ∃ i, shear P (P i) = true) (hd : Diagonal P) :
    ∀ i, mass (markWeight P) (P i) = 2 * markWeight P i := by
  obtain ⟨i,hi⟩ := hs
  have hb : Bounded P (P i) := by
    have h := bounded_run (full_bounded hf i) [false]
    simpa [run,sweep] using h
  apply mass_rigidity hb (hd.reaches_all hi) (markWeight P)
  left
  intro j
  rw [← stripe_mass]
  have h₀ := hd.stripe_lower j false
  have h₁ := hd.stripe_lower j true
  omega

/-- Each stripe of a marked production has exactly one marked occurrence.
    Each stripe of an unmarked production has none. -/
theorem diagonal_mark_stripe {P : Table (Fin 3)} (hf : FullProjection P)
    (hs : ∃ i, shear P (P i) = true) (hd : Diagonal P) (i : Fin 3) (x : Bool) :
    mass (markWeight P) (stripe x (P i)) = markWeight P i := by
  have h := diagonal_mark_mass hf hs hd i
  rw [← stripe_mass] at h
  have h₀ := hd.stripe_lower i false
  have h₁ := hd.stripe_lower i true
  cases x <;> omega

theorem diagonal_no_marks {P : Table (Fin 3)} (hf : FullProjection P)
    (hs : ∃ i, shear P (P i) = true) (hd : Diagonal P)
    {i : Fin 3} (hi : shear P (P i) = false) (j : Fin 3) (hj : j ∈ P i) :
    shear P (P j) = false := by
  have hm := member_mass (q := markWeight P) hj
  rw [diagonal_mark_mass hf hs hd] at hm
  cases h : shear P (P j)
  · rfl
  · simp [markWeight,hi,h] at hm

/-- Order the rows for the one- and two-mark arguments. The third row
    is always unmarked with even length. If the second row is marked,
    the first row has even length. -/
theorem diagonal_mark_cases {P : Table (Fin 3)} (hf : FullProjection P)
    (hs : ∃ i, shear P (P i) = true) (hd : Diagonal P) :
    ∃ a b c, (∀ l, l = a ∨ l = b ∨ l = c) ∧
      shear P (P a) = true ∧ parity (P b) = true ∧
      shear P (P c) = false ∧ parity (P c) = false ∧
      (shear P (P b) = false ∨ (shear P (P b) = true ∧ parity (P a) = false)) := by
  obtain ⟨i,hi⟩ := hs
  have hshear : ∃ i, shear P (P i) = true := ⟨i,hi⟩
  obtain ⟨k,_,hk⟩ := unmarked_exists hd (fun _ => True) (by simp) i True.intro hi
  have hik : i ≠ k := by rintro rfl; simp [hi] at hk
  obtain ⟨j, hij, hjk, cover⟩ :=
    (by decide : ∀ i k : Fin 3, i ≠ k → ∃ j, i ≠ j ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k)
      i k hik
  cases hj : shear P (P j)
  · have hne : parity (P j) ≠ parity (P k) :=
      fun h => hjk (sig_injective hf hshear h (hj.trans hk.symm))
    rcases (by decide : ∀ x y : Bool, x ≠ y → (x = true ∧ y = false) ∨
        (y = true ∧ x = false)) _ _ hne with ⟨x,y⟩ | ⟨x,y⟩
    · exact ⟨i,j,k,cover,hi,x,hk,y,Or.inl hj⟩
    · refine ⟨i,k,j,?_,hi,x,hj,y,Or.inl hk⟩
      intro l
      rcases cover l with h|h|h <;> simp [h]
  · have hne : parity (P i) ≠ parity (P j) :=
      fun h => hij (sig_injective hf hshear h (hi.trans hj.symm))
    have heven : parity (P k) = false := by
      have unique (l) (hl : l ∈ P k) : l = k := by
        have huz := diagonal_no_marks hf hshear hd hk l hl
        rcases cover l with h|h|h
        · simp [h,hi] at huz
        · simp [h,hj] at huz
        · exact h
      cases h : parity (P k)
      · rfl
      · have he := shear_affine (P := P) (w := P k) false true
          (fun l hl => by rw [unique l hl,h]; rfl)
        simp [hk,h] at he
    rcases (by decide : ∀ x y : Bool, x ≠ y → (x = false ∧ y = true) ∨
        (y = false ∧ x = true)) _ _ hne with ⟨x,y⟩ | ⟨x,y⟩
    · exact ⟨i,j,k,cover,hi,y,hk,heven,Or.inr ⟨hj,x⟩⟩
    · refine ⟨j,i,k,?_,hj,y,hk,heven,Or.inr ⟨hi,x⟩⟩
      intro l
      rcases cover l with h|h|h <;> simp [h]

theorem mark_mass_filter (P : Table α) (u : List α) :
    mass (markWeight P) u = (u.filter (fun i => shear P (P i))).length := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [mass_cons,ih]
    cases hi : shear P (P i) <;> simp [markWeight,hi,Nat.add_comm]

/-- The marked occurrence is unique as a position, even if letters repeat. -/
theorem diagonal_one_mark {P : Table (Fin 3)} (hf : FullProjection P)
    (hs : ∃ i, shear P (P i) = true) (hd : Diagonal P)
    {i : Fin 3} (hi : shear P (P i) = true) (x : Bool) :
    ((stripe x (P i)).filter (fun j => shear P (P j))).length = 1 := by
  rw [← mark_mass_filter,diagonal_mark_stripe hf hs hd,markWeight,hi]
  rfl

end ClockSpectra
