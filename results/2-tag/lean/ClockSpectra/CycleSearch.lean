import ClockSpectra.Padding
import ClockSpectra.ProfilesList

/-! Executable search for a finite projected horizon. Existence is a
termination proof. The code tests successive depths starting at zero. -/

namespace ClockSpectra.NonErase
open Profile

private def seekAux (p : Nat → Bool) (hp : ∃ k, p k = true) (n : Nat)
    (hn : n ≤ Classical.choose hp) : {k : Nat // p k = true} :=
  if he : p n = true then ⟨n,he⟩
  else
    have hlt : n < Classical.choose hp := Nat.lt_of_le_of_ne hn
      (fun h => he (h.symm ▸ Classical.choose_spec hp))
    seekAux p hp (n+1) hlt
termination_by Classical.choose hp - n

def seek (p : Nat → Bool) (h : ∃ k, p k = true) : {k : Nat // p k = true} :=
  seekAux p h 0 (Nat.zero_le _)

def repeatIn (Q : Rules) (w : W) (xs : List Bool) : Bool :=
  (List.range (xs.length+1)).any fun j =>
    (List.range j).any fun i => run Q w (xs.take i) == run Q w (xs.take j)

def horizon (Q : Rules) (w : W) (n : Nat) : Bool :=
  (Profile.words n).all (repeatIn Q w)

def balanced (P Q : Rules) (w : W) (n : Nat) : Bool :=
  (Profile.words n).all fun xs =>
    (List.range (n+1)).all fun j => (List.range j).all fun i =>
      run Q w (xs.take i) != run Q w (xs.take j) ||
        (run P w (xs.take i)).length == (run P w (xs.take j)).length

theorem wordLength {xs : List Bool} {n : Nat} (hx : xs ∈ Profile.words n) : xs.length = n := by
  induction n generalizing xs with
  | zero => simp [Profile.words] at hx; simp [hx]
  | succ n ih =>
    obtain ⟨x,_,h⟩ := List.mem_flatMap.mp hx
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact congrArg Nat.succ (ih hw)

theorem horizon_exists {Q : Rules} {w : W} (h : Bounded Q w) :
    ∃ k, horizon Q w k = true := by
  obtain ⟨B,hb⟩ := h
  let states := Cost.words B
  refine ⟨states.length,List.all_eq_true.mpr (fun xs hx => ?_)⟩
  have hn := wordLength hx
  let f := fun i => run Q w (xs.take i)
  apply Classical.byContradiction
  intro hh
  have neq (i j : Nat) (hi : i < j) (hj : j < xs.length+1) : f i ≠ f j := by
    intro eq
    exact hh (List.any_eq_true.mpr ⟨j,List.mem_range.mpr hj,
      List.any_eq_true.mpr ⟨i,List.mem_range.mpr hi,beq_iff_eq.mpr eq⟩⟩)
  let l := List.range (xs.length+1)
  have nd : (l.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun {i j} _ hj hi => neq i j hi (List.mem_range.mp hj))
      List.pairwise_lt_range
  have sub : l.map f ⊆ states := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact Cost.in_words (hb _)
  have ht := nd.length_le_of_subset sub
  rw [List.length_map,List.length_range] at ht
  omega

private theorem shorter_prefix (xs : List Bool) {i j : Nat} (h : i < j) :
    ∃ ys, xs.take j = xs.take i ++ ys := by
  refine ⟨(xs.take j).drop i,?_⟩
  have e := List.take_append_drop i (xs.take j)
  rw [List.take_take,Nat.min_eq_left (Nat.le_of_lt h)] at e
  exact e.symm

theorem bounded_balanced {P : Rules} {e : Fin 3} (he : P e = [e,e])
    {w : W} (hb : Bounded P w) (n : Nat) : balanced P (project P e) w n = true := by
  simp only [balanced,List.all_eq_true,List.mem_range,Bool.or_eq_true,bne_iff_ne,beq_iff_eq]
  intro xs _ j _ i hi
  obtain ⟨ys,hy⟩ := shorter_prefix xs hi
  rw [hy]
  by_cases h : run (project P e) w (xs.take i) = run (project P e) w (xs.take i ++ ys)
  · exact Or.inr (cycle_eq he hb h)
  · exact Or.inl h


theorem balanced_bounded {P : Rules} {e : Fin 3} (he : P e = [e,e])
    {w : W} {n} (hf : horizon (project P e) w n = true)
    (hb : balanced P (project P e) w n = true) : Bounded P w := by
  let Q := project P e
  let paths := (List.range n).flatMap Profile.words
  let size := fun xs => (run P w xs).length
  let B := (paths.map size).sum
  have le {i : Nat} {l : List Nat} (hi : i ∈ l) : i ≤ l.sum := by
    induction l with
    | nil => simp at hi
    | cons x l ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hi with rfl|hi'
      · omega
      · have := ih hi'; omega
  have upper (k : Nat) (xs : List Bool) (hk : xs.length = k) : size xs ≤ B := by
    induction k using Nat.strongRecOn generalizing xs with
    | ind k ih =>
      by_cases hs : xs.length < n
      · exact le (List.mem_map.mpr ⟨xs,List.mem_flatMap.mpr
          ⟨_,List.mem_range.mpr hs,Profile.words_mem xs⟩,rfl⟩)
      let ys := xs.take n
      have hy : ys.length = n := by simp [ys,Nat.min_eq_left (show n ≤ xs.length by omega)]
      have hm : ys ∈ Profile.words n := hy ▸ Profile.words_mem ys
      obtain ⟨j,hj,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp hf _ hm)
      obtain ⟨i,hi,heq⟩ := List.any_eq_true.mp h
      have hj' : j ≤ n := by have := List.mem_range.mp hj; omega
      have hi' := List.mem_range.mp hi
      have heq' : run Q w (ys.take i) = run Q w (ys.take j) := beq_iff_eq.mp heq
      have hbal := List.all_eq_true.mp (List.all_eq_true.mp
          (List.all_eq_true.mp hb _ hm) j (List.mem_range.mpr (by omega))) i hi
      have len : (run P w (ys.take i)).length = (run P w (ys.take j)).length :=
        beq_iff_eq.mp ((Bool.or_eq_true_iff.mp hbal).resolve_left
          (fun h => (bne_iff_ne.mp h) heq'))
      have et (a : Nat) (ha : a ≤ n) : ys.take a = xs.take a := by
        simp only [ys,List.take_take,Nat.min_eq_left ha]
      rw [et i (by omega),et j hj'] at len heq'
      let zs := xs.drop j
      have eq : size (xs.take i ++ zs) = size xs := by
        have a := length_gain he w (xs.take i) zs
        have b := length_gain he w (xs.take j) zs
        unfold Q at heq'
        rw [heq',len] at a
        rw [show xs.take j ++ zs = xs from List.take_append_drop ..] at b
        unfold size
        omega
      rw [← eq]
      exact ih _ (show (xs.take i ++ zs).length < k by
        simp only [List.length_append,List.length_take,zs,List.length_drop];omega) _ rfl
  exact ⟨B,fun xs => upper _ xs rfl⟩

def boundedTest (P : Rules) (e : Fin 3) (w : W) (hb : Bounded (project P e) w) :=
  let n := seek _ (horizon_exists hb)
  balanced P (project P e) w n.val

theorem boundedTest_correct (P : Rules) (e : Fin 3) (he : P e = [e,e])
    (w : W) (hb : Bounded (project P e) w) :
    boundedTest P e w hb = true ↔ Bounded P w :=
  ⟨balanced_bounded he (seek _ (horizon_exists hb)).property,
   fun h => bounded_balanced he h _⟩

end ClockSpectra.NonErase
