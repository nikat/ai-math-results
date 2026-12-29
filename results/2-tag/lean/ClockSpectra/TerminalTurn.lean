import ClockSpectra.TerminalSimple

/-! A one-copy odd sink has no positive power that translates. -/
namespace ClockSpectra.Terminal
open Profile
variable {P : Rules} {j : Fin 3} {w : L}

theorem turn_pow (he : P 2 = []) (ho : Only j (P j))
    (h : parity (P j) = true) (hc : (P j).count j = 1)
    (n : Nat) (x : Bool) : sweep P x (pow (P j) (2*n)) = pow (P j) n := by
  have hp (x) : sweep P x (P j ++ P j) = P j := by
    rw [sweep_append,h,section_pow he ho,section_pow he ho,← pow_add]
    have h0 := Binary.count_stripe j (P j)
    rw [show (stripe x (P j)).count j + (stripe (x ^^ true) (P j)).count j = 1 by
      cases x <;> simp <;> omega,pow_one]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,pow_add,show pow (P j) 2 = P j ++ P j by simp,
      sweep_append,hp,parity_append,Bool.xor_self,Bool.xor_false,ih,pow_succ]

theorem turn_trivial (he : P 2 = []) (ho : Only j (P j))
    (h : parity (P j) = true) (hc : (P j).count j = 1)
    (n : Nat) {m : Mask} (hw : Realizes P (pow (P j) n) m) : n = 0 := by
  have ht (n) : shear P (pow (P j) n) = decide (n%2=1) := by
    have hh : shear P (P j) = true := by
      rw [shear,section_pow he ho,section_pow he ho]
      have h0 := Binary.count_stripe j (P j)
      rcases (show (stripe false (P j)).count j = 0 ∧ (stripe true (P j)).count j = 1 ∨
        (stripe false (P j)).count j = 1 ∧ (stripe true (P j)).count j = 0 by omega)
        with ⟨h₀,h₁⟩|⟨h₀,h₁⟩ <;> simp [h₀,h₁,h]
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ,shear_append,hh,ih]
      apply Bool.eq_iff_iff.mpr; simp; omega
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    have hz := shear_translates hw.2
    rw [ht] at hz
    simp at hz
    by_cases e : n = 0
    · exact e
    have hs := realizes_step hw false
    have eq : n = 2*(n/2) := by omega
    rw [eq,turn_pow he ho h hc] at hs
    have := ih (n/2) (by omega) hs
    omega

theorem pure_child (he : P 2 = []) (hall : ∀ i, Only j (P i)) (u : L) (x) :
    sweep P x (u.flatMap P) = pow (P j) ((stripe x (u.flatMap P)).count j) := by
  apply section_pow he
  intro a ha
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp ha
  exact hall i a hi

def trivialAbove (P : Rules) (i : Fin 3) : Label := if parity (P i) then .III else .II

theorem silent_case (he : P 2 = []) (h : ∀ i, Only 1 (P i))
    (ht : Realizes P (P 1) zero) : Settled P (trivialAbove P 0) 9 := by
  have ha (i) : Realizes P (P i) (atom false (parity (P i))) := by
    refine realizes_iff.mpr ⟨rfl,fun x => ?_⟩
    rw [section_pow he (h i)]
    have hs := pow_atom (ν := false) (a := false) (show Realizes P (P 1) (atom false false) by
      rw [atom_false]; exact ht) ((stripe x (P i)).count 1)
    simp [atom_false] at hs
    exact hs
  unfold trivialAbove
  split
  next h0 =>
    have h' := ha 0
    rw [h0] at h'
    exact uniform_line he (Short.ofGen h') ha
  next h0 =>
    have ht' : ∀ i, parity (P i) = false := by
      intro i
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · exact Bool.eq_false_iff.mpr h0
      · exact ht.2 []
      · rw [he]; rfl
    apply nullCase he
    rintro m ⟨u,hu⟩
    have hx := (parity_character P).ext_sweep (zero_character P) ht' false (double u)
    rw [sweep_double] at hx
    exact (hu.2 []).symm.trans hx

def overTurn (P : Rules) : Label := if 1 ∈ P 0 then .II else trivialAbove P 0

theorem turn_case (he : P 2 = []) (hall : ∀ i, Only 1 (P i))
    (h : parity (P 1) = true) (hc : (P 1).count 1 = 1) : Settled P (overTurn P) 9 := by
  have empty {u : L} {m : Mask} (hw : Realizes P (u.flatMap P) m) (x) :
      (stripe x (u.flatMap P)).count 1 = 0 := by
    have hs := realizes_step hw x
    rw [pure_child he hall] at hs
    exact turn_trivial he (hall _) h hc _ hs
  have vanish {u : L} {m : Mask} (hw : Realizes P (u.flatMap P) m) (i) (hi : i ∈ u) :
      1 ∉ P i := by
    have hl := Binary.count_stripe 1 (u.flatMap P)
    rw [empty hw false,empty hw true] at hl
    exact fun hin => List.count_eq_zero.mp hl.symm (List.mem_flatMap.mpr ⟨i,hi,hin⟩)
  have zeroCase (hh : 1 ∈ P 0 ∨ parity (P 0) ≠ true) : Settled P .II 9 := by
    apply nullCase he
    rintro m ⟨u,hu⟩
    have all (i) (hi : i ∈ u) : parity (P i) = false := by
      have hv := vanish hu i hi
      rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
      · exact Bool.eq_false_iff.mpr (hh.resolve_left hv)
      · exact (hv (List.count_pos_iff.mp (by omega))).elim
      · rw [he]; rfl
    rw [← show parity (u.flatMap P) = m 0 from hu.2 []]
    clear hu
    induction u with
    | nil => rfl
    | cons i u ih =>
      rw [List.flatMap_cons,parity_append,all i (by simp),
        ih (fun a ha => all a (by simp [ha]))]; rfl
  unfold overTurn trivialAbove
  split
  next h0 => exact zeroCase (.inl h0)
  next h0 =>
    split
    next hp =>
      have hr : Realizes P (P 0) (atom false true) := by
        refine realizes_iff.mpr ⟨hp,fun x => ?_⟩
        rw [section_pow he (hall 0),List.count_eq_zero.mpr
          (fun h1 => h0 (stripe_sub _ _ _ h1))]
        exact realizes_nil P
      apply lineCase he (Short.ofGen hr)
      rintro m ⟨u,hu⟩
      have hh : parity (sweep P false (u.flatMap P)) = m 1 := hu.2 [false]
      rw [pure_child he hall,empty hu false] at hh
      exact hh.symm
    next hp => exact zeroCase (.inr hp)

end ClockSpectra.Terminal
