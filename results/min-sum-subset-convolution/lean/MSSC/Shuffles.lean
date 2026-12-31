import Std

/-! Each shuffle permutes labelled positions. If the entries repeat then
equal output words occur repeatedly, exactly as in a uniform choice of the
permutation of positions. Everything is executable without a linear order
or even decidable equality on the letters. -/
namespace MSSC.Covering

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.zero_lt_succ _) ih

variable {α δ : Type}

/-- Choose the next letter and retain all other letters in their order. -/
def picks : List α → List (α × List α)
  | [] => []
  | a :: xs => (a,xs) :: (picks xs).map (fun p => (p.1,a :: p.2))

theorem picks_fst (xs : List α) : (picks xs).map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [picks, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (List.cons a) ih

theorem picks_length (xs : List α) : (picks xs).length = xs.length := by
  simpa only [List.length_map] using congrArg List.length (picks_fst xs)

theorem picks_perm {xs : List α} {p : α × List α} (h : p ∈ picks xs) :
    xs.Perm (p.1 :: p.2) := by
  induction xs generalizing p with
  | nil => simp [picks] at h
  | cons a xs ih =>
    rw [picks, List.mem_cons] at h
    rcases h with h | h
    · subst p; exact List.Perm.refl _
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
      exact ((ih hq).cons a).trans (.swap _ _ _)

theorem picks_map (f : α → δ) (xs : List α) :
    picks (xs.map f) = (picks xs).map (fun p => (f p.1,p.2.map f)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [picks, List.map_cons, ih, List.map_map, Function.comp_def]

private theorem flat_congr {xs : List α} {f g : α → List δ}
    (h : ∀ a ∈ xs, f a = g a) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h a List.mem_cons_self,
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

private theorem flat_perm (xs : List α) (f g : α → List δ)
    (h : ∀ a, (f a).Perm (g a)) : (xs.flatMap f).Perm (xs.flatMap g) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact (h a).append ih

/-- If a continuation is invariant under reordering the remaining letters,
the union of the branches is invariant with all multiplicities preserved. -/
theorem picks_flat_perm {xs ys : List α} (h : xs.Perm ys)
    (f : α × List α → List δ)
    (hf : ∀ (a : α) {l r : List α}, l.Perm r → (f (a,l)).Perm (f (a,r))) :
    ((picks xs).flatMap f).Perm ((picks ys).flatMap f) := by
  induction h generalizing f with
  | nil => exact .nil
  | cons a h ih =>
    simp only [picks, List.flatMap_cons, List.flatMap_map]
    apply List.Perm.append (hf a h)
    apply ih
    exact fun b _ _ p => hf b (p.cons a)
  | trans _ _ ih₁ ih₂ => exact (ih₁ f hf).trans (ih₂ f hf)
  | swap a b rest =>
    simp only [picks, List.map_cons, List.flatMap_cons, List.flatMap_map]
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append List.perm_append_comm
      (flat_perm _ _ _ (fun p => hf p.1 (.swap _ _ _)))

private def shuffleAux : Nat → List α → List (List α)
  | 0, _ => [[]]
  | n+1, xs => (picks xs).flatMap (fun p => (shuffleAux n p.2).map (List.cons p.1))

def shuffles (xs : List α) := shuffleAux xs.length xs

theorem shuffles_nil : shuffles ([] : List α) = [[]] := rfl

theorem shuffles_step {xs : List α} (hne : xs ≠ []) :
    shuffles xs = (picks xs).flatMap (fun p => (shuffles p.2).map (List.cons p.1)) := by
  cases xs with
  | nil => contradiction
  | cons a xs =>
    unfold shuffles
    rw [List.length_cons, shuffleAux]
    apply flat_congr
    intro p hp
    have len := (picks_perm hp).length_eq
    simp only [List.length_cons, Nat.succ.injEq] at len
    rw [len]

private theorem shuffleAux_perm {xs ys : List α} (n : Nat) (h : xs.Perm ys) :
    (shuffleAux n xs).Perm (shuffleAux n ys) := by
  induction n generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    rw [shuffleAux, shuffleAux]
    exact picks_flat_perm h _ (fun a _ _ p => (ih p).map (List.cons a))

theorem shuffles_perm {xs ys : List α} (h : xs.Perm ys) :
    (shuffles xs).Perm (shuffles ys) := by
  unfold shuffles
  rw [h.length_eq]
  exact shuffleAux_perm _ h

private theorem shuffleAux_map (f : α → δ) (n : Nat) (xs : List α) :
    (shuffleAux n xs).map (List.map f) = shuffleAux n (xs.map f) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    simp only [shuffleAux, picks_map, List.map_flatMap, List.flatMap_map]
    apply flat_congr
    intro p _
    rw [← ih, List.map_map, List.map_map]
    rfl

theorem shuffles_map (f : α → δ) (xs : List α) :
    (shuffles xs).map (List.map f) = shuffles (xs.map f) := by
  unfold shuffles
  rw [List.length_map]
  exact shuffleAux_map f _ xs


private theorem flat_length (xs : List α) (f : α → List δ) (k : Nat)
    (h : ∀ x ∈ xs, (f x).length = k) : (xs.flatMap f).length = xs.length * k := by
  rw [List.length_flatMap]
  have eq : xs.map (fun a => (f a).length) = xs.map (Function.const α k) :=
    List.map_inj_left.mpr h
  rw [eq, List.map_const, List.sum_replicate_nat]

private theorem aux_length {xs : List α} {n : Nat} (hz : xs.length = n) :
    (shuffleAux n xs).length = fact n := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [shuffleAux, fact, flat_length _ _ (fact n), picks_length, hz]
    intro p hp
    rw [List.length_map]
    have len := (picks_perm hp).length_eq
    rw [hz, List.length_cons] at len
    exact ih (Nat.succ.inj len.symm)

theorem shuffles_length (xs : List α) : (shuffles xs).length = fact xs.length :=
  aux_length rfl

theorem self_mem_shuffles (xs : List α) : xs ∈ shuffles xs := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons a xs ih =>
    rw [shuffles_step (by simp)]
    exact List.mem_flatMap.mpr ⟨(a,xs), List.mem_cons_self, List.mem_map.mpr ⟨xs,ih,rfl⟩⟩

private theorem aux_mem {xs ys : List α} {n : Nat} (hz : xs.length = n)
    (h : ys ∈ shuffleAux n xs) : xs.Perm ys := by
  induction n generalizing xs ys with
  | zero =>
    rw [List.length_eq_zero_iff.mp hz]
    rw [shuffleAux] at h
    rw [List.mem_singleton.mp h]
  | succ n ih =>
    rw [shuffleAux] at h
    obtain ⟨p,hp,hy⟩ := List.mem_flatMap.mp h
    obtain ⟨zs,hz',rfl⟩ := List.mem_map.mp hy
    have len := (picks_perm hp).length_eq
    rw [hz, List.length_cons] at len
    exact (picks_perm hp).trans ((ih (Nat.succ.inj len.symm) hz').cons _)

theorem shuffles_mem {xs ys : List α} : ys ∈ shuffles xs ↔ xs.Perm ys :=
  ⟨aux_mem rfl, fun h => (shuffles_perm h).mem_iff.mpr (self_mem_shuffles _)⟩

private theorem distinct_heads {ps : List (α × List α)}
    (h : (ps.map Prod.fst).Nodup) (f : List α → List (List α))
    (hf : ∀ p ∈ ps, (f p.2).Nodup) :
    (ps.flatMap (fun p => (f p.2).map (List.cons p.1))).Nodup := by
  induction ps with
  | nil => exact List.nodup_nil
  | cons p ps ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨?_, ih h.2 (fun q hq => hf q (List.mem_cons_of_mem _ hq)), ?_⟩
    · exact (hf p List.mem_cons_self).map (List.cons p.1)
        (fun a b ne heq => ne (List.cons.inj heq).2)
    · intro a ha b hb heq
      obtain ⟨q,hq,hb⟩ := List.mem_flatMap.mp hb
      obtain ⟨as,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨bs,_,rfl⟩ := List.mem_map.mp hb
      exact h.1 (List.mem_map.mpr ⟨q,hq,(List.cons.inj heq).1.symm⟩)

private theorem aux_nodup {xs : List α} {n : Nat} (hz : xs.length = n) (h : xs.Nodup) :
    (shuffleAux n xs).Nodup := by
  induction n generalizing xs with
  | zero => simp [shuffleAux]
  | succ n ih =>
    rw [shuffleAux]
    apply distinct_heads (by rwa [picks_fst])
    intro p hp
    have pm := picks_perm hp
    have len := pm.length_eq
    rw [hz, List.length_cons] at len
    exact ih (Nat.succ.inj len.symm) (List.nodup_cons.mp (h.perm pm)).2

theorem shuffles_nodup {xs : List α} (h : xs.Nodup) : (shuffles xs).Nodup :=
  aux_nodup rfl h

end MSSC.Covering
