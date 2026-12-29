import ClockSpectra.BinaryBase

/-! Integer potentials on reachable words. -/
namespace ClockSpectra.Binary
variable {α : Type} {P : Table α} {A B : α}

theorem split_stat (P : Table α) (f : List α → Nat) (hf : ∀ u v, f (u ++ v) = f u + f v)
    (w : List α) : f (sweep P false w) + f (sweep P true w) = f (w.flatMap P) := by
  induction w with
  | nil => exact (hf [] []).symm
  | cons i w ih =>
    change f (P i ++ sweep P true w) + f (sweep P false w) = f (P i ++ w.flatMap P)
    rw [hf,hf]
    omega

theorem split_len (P : Table α) (w : List α) :
    (sweep P false w).length + (sweep P true w).length = (w.flatMap P).length :=
  split_stat P List.length (fun _ _ => List.length_append) w

theorem maximal {w : List α} (h : Bounded P w) (f : List α → Nat)
    (hbound : ∀ u, f u ≤ u.length) :
    ∃ u, f w ≤ f u ∧ Bounded P u ∧ ∀ x, f (sweep P x u) ≤ f u := by
  obtain ⟨M,hM⟩ := h
  suffices ∀ k, M ≤ f w + k →
      ∃ u, f w ≤ f u ∧ Bounded P u ∧ ∀ x, f (sweep P x u) ≤ f u from this M (by omega)
  intro k
  induction k generalizing w with
  | zero =>
    intro h
    refine ⟨w,Nat.le_refl _,⟨M,hM⟩,fun x => ?_⟩
    exact Nat.le_trans (hbound _) (Nat.le_trans (hM [x]) (by omega))
  | succ k ih =>
    intro h
    by_cases h' : ∀ x, f (sweep P x w) ≤ f w
    · exact ⟨w,Nat.le_refl _,⟨M,hM⟩,h'⟩
    obtain ⟨x,hx⟩ := Classical.not_forall.mp h'
    obtain ⟨u,hu,hb,hm⟩ := ih (w := sweep P x w) (fun xs => hM (x :: xs)) (by omega)
    exact ⟨u,by omega,hb,hm⟩

theorem rep_len {w : List α} (h : ∀ i ∈ w, (P i).length ≥ 2) :
    (w.flatMap P).length ≥ 2*w.length ∧
    ((w.flatMap P).length = 2*w.length → ∀ i ∈ w, (P i).length = 2) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    have hi := h i (by simp)
    obtain ⟨hw,he⟩ := ih (fun j hj => h j (by simp [hj]))
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    refine ⟨by omega, fun e j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|hm
    · omega
    · exact he (by omega) j hm

theorem length_two_at_max (hn : ∀ i, 2 ≤ (P i).length) {w : List α}
    (hw : ∀ x, (sweep P x w).length ≤ w.length) :
    (∀ i ∈ w, (P i).length = 2) ∧ ∀ x, (sweep P x w).length = w.length := by
  obtain ⟨h,he⟩ := rep_len (w := w) (fun i _ => hn i)
  have := split_len P w
  have h₀ := hw false
  have h₁ := hw true
  exact ⟨he (by omega),by intro x; cases x <;> omega⟩

theorem terminal (hn : ∀ i, 2 ≤ (P i).length) {w : List α}
    (hb : Bounded P w) (hw : w ≠ []) :
    ∃ i, (P i).length = 2 ∧ ∀ j ∈ P i, (P j).length = 2 := by
  obtain ⟨M,hM⟩ := hb
  have lp := List.length_pos_iff.mpr hw
  suffices ∀ k, M ≤ w.length + k →
      ∃ i, (P i).length = 2 ∧ ∀ j ∈ P i, (P j).length = 2 from this M (by omega)
  intro k
  induction k using Nat.strongRecOn generalizing w with
  | ind k ih =>
    intro h
    have cont (x) (hx : w.length < (sweep P x w).length) :
        ∃ i, (P i).length = 2 ∧ ∀ j ∈ P i, (P j).length = 2 := by
      have hb : (sweep P x w).length ≤ M := hM [x]
      exact ih (k-1) (by omega) (w := sweep P x w) (by intro he; simp [he] at hx)
        (fun xs => hM (x :: xs)) (by omega) (by omega)
    by_cases e : ∀ x, (sweep P x w).length ≤ w.length
    case neg =>
      obtain ⟨x,hx⟩ := Classical.not_forall.mp e
      exact cont x (by omega)
    obtain ⟨he,hl⟩ := length_two_at_max hn e
    by_cases e' : ∀ x y, (sweep P y (sweep P x w)).length ≤ w.length
    case neg =>
      obtain ⟨x,hx⟩ := Classical.not_forall.mp e'
      obtain ⟨y,hy⟩ := Classical.not_forall.mp hx
      have hb : (sweep P y (sweep P x w)).length ≤ M := hM [x,y]
      exact ih (k-1) (by omega) (w := sweep P y (sweep P x w)) (by intro he; simp [he] at hy)
        (fun xs => hM (x :: y :: xs)) (by omega) (by omega)
    cases w with
    | nil => contradiction
    | cons i w =>
      refine ⟨i,he i (by simp),fun j hj => ?_⟩
      have hx := (length_two_at_max hn (w := sweep P false (i :: w))
        (fun y => Nat.le_trans (e' false y) (Nat.le_of_eq (hl false).symm))).1
      exact hx j (by simp [sweep,hj])

variable [DecidableEq α]

theorem decompose (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B) (w : List α) :
    w.length = w.count A + w.count B := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases c i with rfl|rfl
    · simp [List.count_cons_of_ne ne,ih]; omega
    · simp [List.count_cons_of_ne ne.symm,ih,Nat.add_assoc]

theorem clock_count (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B) (P : Table α) (w : List α) (i : α) :
    (sweep P false w).count i + (sweep P true w).count i =
      w.count A * (P A).count i + w.count B * (P B).count i := by
  rw [split_stat P (fun u => u.count i) (fun _ _ => List.count_append)]
  induction w with
  | nil => simp
  | cons l w ih =>
    rcases c l with rfl|rfl
    · simp only [List.flatMap_cons,List.count_append,List.count_cons_self,List.count_cons_of_ne ne,
        ih,Nat.add_mul,Nat.one_mul]; omega
    · simp only [List.flatMap_cons,List.count_append,List.count_cons_self,List.count_cons_of_ne ne.symm,
        ih,Nat.add_mul,Nat.one_mul]; omega

theorem count_bound {w : List α} (ne : A ≠ B) (c : ∀ i, i = A ∨ i = B)
    (h : Bounded P w) (ha : A ∈ w) : (P A).count A ≤ 2 := by
  obtain ⟨u,hu,_,he⟩ := maximal h (fun v => v.count A) (fun _ => List.count_le_length)
  have hp := List.count_pos_iff.mpr ha
  apply Nat.le_of_not_gt
  intro gt
  have hh := Nat.mul_le_mul_left (u.count A) gt
  have hl := clock_count ne c P u A
  have h0 : (sweep P false u).count A ≤ u.count A := he false
  have h1 : (sweep P true u).count A ≤ u.count A := he true
  omega

end ClockSpectra.Binary
