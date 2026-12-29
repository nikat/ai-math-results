import ClockSpectra.TerminalSink

/-! Two-section constructions above a sink. -/
namespace ClockSpectra.Terminal
open Profile
variable {P : Rules} {i j : Fin 3} {ν : Bool} {w : L}

theorem unique_mask {m k : Mask} (hm : Realizes P w m) (hk : Realizes P w k) : m = k := by
  funext n
  simpa using (hm.2 (List.replicate n false)).symm.trans (hk.2 (List.replicate n false))

def Atomic (P : Rules) (ν : Bool) (w : L) := Realizes P w (atom ν (parity w))
def Simple (P : Rules) (ν : Bool) (w : L) := ∀ x, Atomic P ν (sweep P x w)

theorem atomic_of {a : Bool} (h : Realizes P w (atom ν a)) : Atomic P ν w := by
  unfold Atomic
  rw [show parity w = a from h.2 []]
  exact h

theorem atomic_nil (P : Rules) (ν : Bool) : Atomic P ν [] := by
  unfold Atomic; rw [parity_nil,atom_false]; exact realizes_nil P

theorem atomic_app {u v : L} (hu : Atomic P ν u) (hv : Atomic P ν v) : Atomic P ν (u ++ v) := by
  have hh := realizes_add hu hv
  rw [atom_sum,← parity_append] at hh
  exact hh

theorem atomic_all (h : ∀ i, Atomic P ν (P i)) (u : L) : Atomic P ν (u.flatMap P) := by
  induction u with
  | nil => exact atomic_nil _ _
  | cons i u ih => exact atomic_app (h i) ih

theorem simple_all (h : ∀ i, Simple P ν (P i)) (u : L) : Simple P ν (u.flatMap P) := by
  induction u with
  | nil => exact fun _ => atomic_nil _ _
  | cons i u ih =>
    intro x
    rw [List.flatMap_cons,sweep_append]
    exact atomic_app (h i x) (ih _)

theorem uniform_line (he : P 2 = []) (ht : Short P (atom ν true) 1)
    (h : ∀ i, Atomic P ν (P i)) : Settled P (line ν) 9 := by
  apply lineCase he ht
  rintro m ⟨u,hu⟩
  rw [unique_mask hu (atomic_all h u)]
  rfl

theorem simple_up (h : ∀ i, Simple P ν (P i)) (m) (hm : Real P m) : shift m = atom ν (m 1) := by
  obtain ⟨u,hu⟩ := hm
  have hx := realizes_step hu false
  have eq := unique_mask hx (simple_all h u false)
  rw [show parity (sweep P false (u.flatMap P)) = m 1 from hu.2 [false]] at eq
  exact eq

theorem simple_power {a : Bool} (he : P 2 = []) (ho : Only j w)
    (ht : Realizes P (P j) (atom ν a)) : Simple P ν w := by
  intro x
  rw [section_pow he ho]
  exact atomic_of (pow_atom ht _)

theorem simple_equal (h : Simple P ν w)
    (he : parity (sweep P false w) = parity (sweep P true w)) :
    Realizes P w (prepend (parity w) (atom ν (parity (sweep P false w)))) := by
  refine realizes_iff.mpr ⟨rfl,fun x => ?_⟩
  cases x
  · exact h false
  · rw [he]; exact h true

theorem simple_square (h : Simple P ν w) (hp : parity w = true)
    (he : parity (sweep P false w) ≠ parity (sweep P true w)) :
    Realizes P (w ++ w) (prepend false (atom ν true)) := by
  refine realizes_iff.mpr ⟨by simp [parity_append,prepend],fun x => ?_⟩
  rw [sweep_append,hp]
  have hd := atomic_app (h x) (h (x ^^ true))
  unfold Atomic at hd
  rw [parity_append,show (parity (sweep P x w) ^^ parity (sweep P (x ^^ true) w)) = true by
    cases x <;> simp only [Bool.false_xor,Bool.true_xor,Bool.not_true] <;> exact (by decide : ∀ a b : Bool, a ≠ b → (a ^^ b) = true) _ _ (by first | exact he | exact Ne.symm he)] at hd
  exact hd

theorem simple_witness (ht : Realizes P (P j) (atom ν true))
    (hi : Simple P ν (P i)) (hj : Simple P ν (P j))
    (he : parity (sweep P false (P i)) ≠ parity (sweep P true (P i))) :
    Short P (prepend false (atom ν true)) 4 := by
  cases hx : parity (P i) with
  | true =>
    exact ⟨[i,i],by simp,by simpa using simple_square hi hx he⟩
  | false =>
    have hh : Simple P ν (P i ++ P j) := by
      intro x
      rw [sweep_append]
      exact atomic_app (hi x) (hj _)
    have hp : parity (P i ++ P j) = true := by
      rw [parity_append,hx,Bool.false_xor]; exact ht.2 []
    have eq (x) : parity (sweep P x (P j)) = (ν && true) := ht.2 [x]
    have hn : parity (sweep P false (P i ++ P j)) ≠ parity (sweep P true (P i ++ P j)) := by
      simp only [sweep_append,parity_append,eq]
      exact fun h => he (Bool.xor_left_inj.mp h)
    exact ⟨[i,j,i,j],by simp,by simpa [List.append_assoc] using simple_square hh hp hn⟩

def above (P : Rules) (i : Fin 3) (ν : Bool) : Label :=
  let q := ν && parity (P i)
  if parity (sweep P false (P i)) = q ∧ parity (sweep P true (P i)) = q
  then line ν else plane ν

theorem simple_case (he : P 2 = []) (c : ∀ a, a = i ∨ a = j ∨ a = 2)
    (ht : Realizes P (P j) (atom ν true)) (hi : Simple P ν (P i)) (hj : Simple P ν (P j)) :
    Settled P (above P i ν) 9 := by
  have hh := Short.ofGen ht
  have hs (u) : Simple P ν (P u) := by
    rcases c u with e|e|e
    · rw [e]; exact hi
    · rw [e]; exact hj
    · rw [e,he]; exact fun _ => atomic_nil _ _
  unfold above
  dsimp only
  split
  next h =>
    apply uniform_line he hh
    intro u
    rcases c u with e|e|e
    · rw [e]
      have hu := simple_equal hi (h.1.trans h.2.symm)
      rw [h.1,show prepend (parity (P i)) (atom ν (ν && parity (P i))) =
          atom ν (parity (P i)) by
            funext n; match n with
            | 0 | 1 => rfl
            | _+2 => cases ν <;> rfl] at hu
      exact hu
    · rw [e]; exact atomic_of ht
    · rw [e,he]; exact atomic_nil _ _
  next h =>
    by_cases hg : parity (sweep P false (P i)) = parity (sweep P true (P i))
    · exact planeCase he hh (Short.ofGen (simple_equal hi hg)) (by decide)
        (fun e => h ⟨e,hg.symm.trans e⟩) (simple_up hs)
    · exact planeCase he hh (simple_witness ht hi hj hg) (by decide)
        (by cases ν <;> decide) (simple_up hs)

end ClockSpectra.Terminal
