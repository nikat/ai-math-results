import ClockSpectra.FourDefs

/-!
# Exact metric for the four-letter walk

Words are read from right to left. The distance covered so far, plus
the distance back to zero, dominates twice the width of the interval
spanned by the lit sites, the cursor, and the origin. Conversely one
can go to the left endpoint, traverse the interval while toggling just
the prescribed sites, and return from the right endpoint.
-/

namespace ClockSpectra.Four
open Letter

theorem sites_nodup (w : List Letter) : (sites w).Nodup := by
  induction w with
  | nil => exact List.nodup_nil
  | cons i w ih =>
    cases i
    · exact ih
    · exact ih
    · rw [sites,toggle]
      split
      · exact ih.erase _
      · exact List.nodup_cons.mpr ⟨by assumption,ih⟩
    · exact ih

private theorem right_bound (xs : List Int) (n : Nat) :
    right xs ≤ n ↔ ∀ i ∈ xs, i.toNat ≤ n := by
  induction xs with
  | nil => simp [right]
  | cons x xs ih =>
    change max x.toNat (right xs) ≤ n ↔ _
    rw [Nat.max_le, ih, List.forall_mem_cons]

private theorem left_bound (xs : List Int) (n : Nat) :
    left xs ≤ n ↔ ∀ i ∈ xs, (-i).toNat ≤ n := by
  induction xs with
  | nil => simp [left]
  | cons x xs ih =>
    change max (-x).toNat (left xs) ≤ n ↔ _
    rw [Nat.max_le, ih, List.forall_mem_cons]

theorem radius_mono {xs ys : List Int} (h : xs ⊆ ys) : radius xs ≤ radius ys := by
  unfold radius
  apply Nat.add_le_add
  · exact (right_bound ..).mpr fun i hi => (right_bound ..).mp (Nat.le_refl _) i (h hi)
  · exact (left_bound ..).mpr fun i hi => (left_bound ..).mp (Nat.le_refl _) i (h hi)

theorem radius_perm {xs ys : List Int} (h : xs.Perm ys) : radius xs = radius ys :=
  Nat.le_antisymm (radius_mono (fun _ hi => h.mem_iff.mp hi))
    (radius_mono (fun _ hi => h.mem_iff.mpr hi))

private theorem radius_cons (i : Int) (xs : List Int) :
    radius (i :: xs) = max i.toNat (right xs) + max (-i).toNat (left xs) := rfl

private theorem toggle_length (i : Int) (xs : List Int) :
    (toggle i xs).length ≤ xs.length + 1 := by
  rw [toggle]
  split
  · exact Nat.le_trans List.length_erase_le (Nat.le_succ _)
  · exact Nat.le_refl _

private theorem toggle_radius (i : Int) (xs : List Int) :
    radius (i :: toggle i xs) ≤ radius (i :: xs) := by
  apply radius_mono
  intro k hk
  rw [List.mem_cons] at hk ⊢
  rcases hk with he | ht
  · exact Or.inl he
  · unfold toggle at ht
    split at ht
    · exact Or.inr (List.mem_of_mem_erase ht)
    · exact List.mem_cons.mp ht

/-- A single step increases the required width by at most one. In the
    case of an increase the cursor has also gone farther from zero. -/
private theorem step_left (i : Int) (xs : List Int) :
    2 * radius ((i-1) :: xs) + i.natAbs ≤ 2 * radius (i :: xs) + 1 + (i-1).natAbs := by
  rw [radius_cons,radius_cons]
  omega

private theorem step_right (i : Int) (xs : List Int) :
    2 * radius ((i+1) :: xs) + i.natAbs ≤ 2 * radius (i :: xs) + 1 + (i+1).natAbs := by
  rw [radius_cons,radius_cons]
  omega

/-- The potential bound works for open walks too. -/
theorem walk_bound (w : List Letter) :
    (sites w).length + 2 * radius (pos w :: sites w) ≤ w.length + (pos w).natAbs := by
  induction w with
  | nil => decide
  | cons i w ih =>
    cases i <;> simp only [sites,pos,List.length_cons]
    · have := step_left (pos w) (sites w)
      omega
    · have := step_right (pos w) (sites w)
      omega
    · have hl := toggle_length (pos w) (sites w)
      have hr := toggle_radius (pos w) (sites w)
      omega
    · omega

theorem walk_lower (w : List Letter) (h : pos w = 0) :
    (sites w).length + 2 * radius (sites w) ≤ w.length := by
  have := walk_bound w
  rw [h,radius_cons] at this
  simpa [radius] using this

/-- On arrival at a site, move it from the target list to the lit list
    if requested. The two lists are kept disjoint by the cursor bound. -/
private theorem visit (w : List Letter) (xs : List Int) (h : xs.Nodup)
    (high : Int) (bounds : ∀ i ∈ xs, pos w ≤ i ∧ i ≤ high)
    (done : ∀ i ∈ sites w, i < pos w) :
    ∃ u ys, pos u = pos w ∧ (ys : List Int).Nodup ∧
      (∀ i ∈ ys, pos w < i ∧ i ≤ high) ∧ (∀ i ∈ sites u, i ≤ pos w) ∧
      (ys ++ sites u).Perm (xs ++ sites w) ∧ u.length + ys.length = w.length + xs.length := by
  by_cases here : pos w ∈ xs
  · have fresh : pos w ∉ sites w := fun hmem => Int.lt_irrefl _ (done _ hmem)
    have put : sites (z :: w) = pos w :: sites w := by simp [sites, toggle, fresh]
    refine ⟨z :: w, xs.erase (pos w), rfl, h.erase _, ?_, ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨hne,hin⟩ := h.mem_erase_iff.mp hi
      obtain ⟨hl,hr⟩ := bounds i hin
      omega
    · intro i hi
      rw [put,List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact Int.le_refl _
      · exact Int.le_of_lt (done i hi)
    · rw [put]
      exact List.perm_middle.trans ((List.perm_cons_erase here).symm.append_right _)
    · have hl := (List.perm_cons_erase here).length_eq
      rw [List.length_cons] at hl ⊢
      omega
  · refine ⟨w,xs,rfl,h,?_,fun i hi => Int.le_of_lt (done i hi),List.Perm.refl _,rfl⟩
    intro i hi
    obtain ⟨hl,hr⟩ := bounds i hi
    have hne : i ≠ pos w := by rintro rfl; contradiction
    omega

/-- Traverse n edges to the right, including both endpoint visits. -/
private theorem traverse (n : Nat) (w : List Letter) (xs : List Int) (h : xs.Nodup)
    (bounds : ∀ i ∈ xs, pos w ≤ i ∧ i ≤ pos w + n)
    (done : ∀ i ∈ sites w, i < pos w) :
    ∃ v, pos v = pos w + n ∧ (sites v).Perm (xs ++ sites w) ∧
      v.length = w.length + n + xs.length := by
  induction n generalizing w xs with
  | zero =>
    obtain ⟨u,ys,hp,_,hb,_,hp',hl⟩ := visit w xs h _ bounds done
    have e : ys = [] := List.eq_nil_iff_forall_not_mem.mpr (by
      intro i hi
      specialize hb i hi
      omega)
    subst ys
    exact ⟨u,by simpa using hp, hp', by simpa using hl⟩
  | succ n ih =>
    obtain ⟨u,ys,hp,hn,hb,hd,hp',hl⟩ := visit w xs h _ bounds done
    have st : pos (D :: u) = pos w + 1 := by rw [pos, hp]
    have nextBounds : ∀ i ∈ ys, pos (D :: u) ≤ i ∧ i ≤ pos (D :: u) + n := by
      intro i hi
      specialize hb i hi
      omega
    have nextDone : ∀ i ∈ sites (D :: u), i < pos (D :: u) := by
      intro i hi
      change i ∈ sites u at hi
      specialize hd i hi
      omega
    obtain ⟨v,hv,hp'',hlen⟩ := ih (D :: u) ys hn nextBounds nextDone
    rw [List.length_cons] at hlen
    exact ⟨v,by omega,hp''.trans hp',by omega⟩

private theorem move_left (n : Nat) (w : List Letter) :
    let v := List.replicate n I ++ w
    pos v = pos w - n ∧ sites v = sites w ∧ v.length = n + w.length := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.replicate_succ, List.cons_append, pos, sites, List.length_cons]
    exact ⟨by omega, ih.2.1, by omega⟩

/-- The extremal tour visits every prescribed site once on its rightward
    leg, including zero when necessary. Empty and singleton supports are allowed. -/
theorem walk_upper (xs : List Int) (h : xs.Nodup) :
    ∃ w : List Letter, pos w = 0 ∧ (sites w).Perm xs ∧
      w.length = xs.length + 2 * radius xs := by
  let u := List.replicate (left xs) I ++ []
  have pu : pos u = -(left xs : Int) := by
    simpa only [pos, Int.zero_sub] using (move_left (left xs) []).1
  have su : sites u = [] := (move_left (left xs) []).2.1
  have lu : u.length = left xs := (move_left (left xs) []).2.2
  have bounds : ∀ i ∈ xs, pos u ≤ i ∧ i ≤ pos u + radius xs := by
    intro i hi
    have hr := (right_bound xs _).mp (Nat.le_refl _) i hi
    have hl := (left_bound xs _).mp (Nat.le_refl _) i hi
    unfold radius
    omega
  obtain ⟨v,hv,hs,hl⟩ := traverse (radius xs) u xs h bounds (by simp [su])
  obtain ⟨hp,hs',hl'⟩ := move_left (right xs) v
  refine ⟨List.replicate (right xs) I ++ v, ?_, ?_, ?_⟩
  · unfold radius at hv
    omega
  · rw [hs']
    simpa [su] using hs
  · unfold radius at hl ⊢
    omega

end ClockSpectra.Four
