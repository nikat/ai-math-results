import ClockSpectra.Rigidity
import ClockSpectra.Restricted
import ClockSpectra.Third
import ClockSpectra.Signature

/-!
# Exact multiplicities in the nonzero diagonal branch

A closed subalphabet carrying a mark needs at least three letters.
Indeed the all-ones vector, the parity vector and its image under the
incidence matrix are independent there. Apply this on the closed
support supplied by the same maximum principle as for the primitive law.
-/

namespace ClockSpectra
variable {α : Type} {P : Table α}

def markWeight (P : Table α) (i : α) : Nat := (shear P (P i)).toNat

private theorem first_production (P : Table α) (i : α) : sweep P false [i] = P i := by
  simp [sweep]

theorem Diagonal.at_production (hd : Diagonal P) (i : α) (x : Bool) :
    shear P (sweep P x (P i)) = shear P (P i) := by
  simpa only [first_production] using hd false [i] x

private theorem transfer_diagonal (hd : Diagonal P) (i : α) :
    transfer P (shear P) (P i) = false := by
  simp [transfer, hd.at_production]

/-- Apply the incidence matrix over F₂ to an affine relation on a row. -/
private theorem transfer_relation {w : List α} (a b c : Bool)
    (h : ∀ i ∈ w, (a ^^ (b && parity (P i)) ^^ (c && shear P (P i))) = false) :
    ((a && parity w) ^^ (b && shear P w) ^^ (c && transfer P (shear P) w)) = false := by
  induction w with
  | nil => simp [shear,transfer,sweep]
  | cons i w ih =>
    rw [List.forall_mem_cons] at h
    have u : shear P [i] = parity (P i) := by simp [shear,sweep]
    have v : transfer P (shear P) [i] = shear P (P i) := by simp [transfer,sweep,shear]
    rw [show i::w = [i]++w from rfl,parity_append,shear_append,(shear_character P).transfer_append,
      u,v,show parity [i] = true from rfl]
    have mix (x y z r s t : Bool) :
        ((x ^^ y) ^^ (z ^^ r) ^^ (s ^^ t)) = ((x ^^ z ^^ s) ^^ (y ^^ r ^^ t)) := by
      simp only [Bool.xor_left_comm,Bool.xor_comm]
    simp only [Bool.and_xor_distrib_left,Bool.and_true]
    rw [mix,h.1,ih h.2]; rfl

/-- On any closed support containing a mark, the columns 1,r,s are
independent. They form the chain 1 ↦ r ↦ s ↦ 0 under the incidence matrix. -/
theorem Diagonal.independent (hd : Diagonal P) (C : α → Prop)
    (closed : ∀ i, C i → ∀ j ∈ P i, C j)
    (i : α) (hi : C i) (si : shear P (P i) = true) (a b c : Bool)
    (h : ∀ j, C j → (a ^^ (b && parity (P j)) ^^ (c && shear P (P j))) = false) :
    a = false ∧ b = false ∧ c = false := by
  have step (p q r : Bool)
      (e : ∀ j, C j → (p ^^ (q && parity (P j)) ^^ (r && shear P (P j))) = false)
      (j) (hj : C j) :
      (false ^^ (p && parity (P j)) ^^ (q && shear P (P j))) = false := by
    have g := transfer_relation (P := P) (w := P j) p q r
      (fun k hk => e k (closed _ hj _ hk))
    simpa [transfer_diagonal hd] using g
  have once := step _ _ _ h
  have a0 : a = false := by simpa [si] using step _ _ _ once i hi
  have b0 : b = false := by simpa [si,a0] using once i hi
  exact ⟨a0,b0,by simpa [si,a0,b0] using h i hi⟩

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
  intro none
  have h := hd.independent C closed i hi si true false true
    (fun j hj => by
      cases e : shear P (P j)
      · exact (none ⟨j,hj,e⟩).elim
      · rfl)
  exact Bool.false_ne_true h.1.symm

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
  apply Ne.symm Bool.false_ne_true
  refine (hd.independent C closed i hi si (parity (P j)) true
    (parity (P i) ^^ parity (P j)) ?_).2.1
  intro l hl
  have hlk : l ≠ k := fun h => hk (h ▸ hl)
  rcases show l = i ∨ l = j by omega with rfl|rfl <;> simp [si,sj,Bool.xor_comm]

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
  have bound (j) : markWeight P j ≤ 1 := by
    unfold markWeight; cases shear P (P j) <;> decide
  have mono (j) : 2 * markWeight P j ≤ mass (markWeight P) (P j) := by
    rw [← stripe_mass]
    have := hd.stripe_lower j false
    have := hd.stripe_lower j true
    omega
  have pos : 0 < mass (markWeight P) [i] := by simp [markWeight,hi]
  obtain ⟨C,closed,eq,⟨k,hk,pk⟩,_⟩ := peak_support (full_bounded hf i) bound mono pos
  have sk : shear P (P k) = true := (by decide : ∀ b : Bool, 0 < b.toNat → b = true) _ pk
  exact fun j => eq j (support_full hd C closed k hk sk j)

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
      · have he := transfer_relation (P := P) (w := P k) true true false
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
