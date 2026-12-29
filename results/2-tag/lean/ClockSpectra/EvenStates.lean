import ClockSpectra.EvenLower

namespace ClockSpectra.EvenLower
open Geometry Terminal
variable {P : Rules} {s z : Bool} {l u : Bool → Nat} {i m j v : Nat}

theorem Setup.split_good (h : Setup P s) (g : Split P s l u)
    (good : l true = 0 ∧ u false = 0) : Realizes P (P 0) (atom true true) := by
  have state (xs : List Bool) : ∃ a b, a ≤ l false ∧ b ≤ u true ∧
      run P (P 0) xs = singleBlock P a b := by
    have aux (w : List Bool) (a b : Nat) (ha : a ≤ l false) (hb : b ≤ u true) :
        ∃ i j, i ≤ l false ∧ j ≤ u true ∧
          run P (singleBlock P a b) w = singleBlock P i j := by
      induction w generalizing a b with
      | nil => exact ⟨a,b,ha,hb,rfl⟩
      | cons y w ih =>
        obtain ⟨x,rfl⟩ : ∃ x, y = (s ^^ x) := ⟨s ^^ y,by simp⟩
        rw [run,h.split_next g]
        apply ih <;> cases x <;> simp [good.1,good.2,ha,hb]
    simpa [singleBlock] using aux xs 0 0 (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨⟨(singleBlock P (l false) (u true)).length,fun xs => ?_⟩,fun xs => ?_⟩
  · obtain ⟨a,b,ha,hb,he⟩ := state xs
    rw [he]
    simp only [singleBlock,List.length_append,h.tlen]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ ha)
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ hb) _)
  · obtain ⟨a,b,_,_,he⟩ := state xs
    rw [he]
    simp only [singleBlock,parity_append,h.tpar,h.active]
    cases xs.length <;> rfl

theorem Setup.together_step (h : Setup P s) (g : Together P s z i m j v) (x : Bool) :
    sweep P (s ^^ x) (P 0) = if x = z then twoBlock P i m j else T P v := by
  rw [reduced_sweep h.erase]
  change (src P (s ^^ x)).flatMap P = _
  by_cases hx : x = z
  · simp only [hx,g.1,Geometry.double,List.flatMap_append,List.flatMap_cons,ty,twoBlock,ite_true]
  · have e : x = !z := by cases x <;> cases z <;> simp_all
    rw [ite_eq_right hx,e,g.2,ty]


theorem Setup.together_next (h : Setup P s) (g : Together P s z i m j v)
    (x : Bool) (a b : Nat) :
    ∃ a' b', a'+b' = (if x then a+b else m) + i+j+v ∧
       sweep P (s ^^ x) (twoBlock P a m b) = twoBlock P a' m b' := by
  unfold twoBlock
  rw [sweep_append,h.tpar,Bool.xor_false,sweep_append,h.active,
    show (s ^^ x ^^ true) = (s ^^ (!x)) by cases x <;> simp,
    sweep_append,h.tpar,Bool.xor_false,sweep_append,h.active,
    show (s ^^ (!x) ^^ true) = (s ^^ x) by cases x <;> simp,
    h.tsweep,h.tsweep,h.tsweep,h.together_step g,h.together_step g]
  by_cases hx : x = z
  · have h' : (!x) ≠ z := by subst z; cases x <;> decide
    rw [ite_eq_left hx,ite_eq_right h']
    refine ⟨(if x then a else 0)+i,j+(if !x then m else 0)+v+(if x then b else 0),?_,?_⟩
    · cases x <;> simp <;> omega
    · simp only [tadd,twoBlock,List.append_assoc]
  · have he : (!x) = z := by cases x <;> cases z <;> simp_all
    rw [ite_eq_right hx,ite_eq_left he]
    refine ⟨(if x then a else 0)+v+(if !x then m else 0)+i,j+(if x then b else 0),?_,?_⟩
    · cases x <;> simp <;> omega
    · simp only [tadd,twoBlock,List.append_assoc]

theorem Setup.together_bad (h : Setup P s) (g : Together P s z i m j v)
    (bad : i+j+v ≠ 0) : ¬Bounded P [0] := by
  have hh : ¬Bounded P (twoBlock P i m j) := by
    apply grow (P := P) (fun a b => twoBlock P a m b) (s ^^ true) _ _ i j
    · intro a b
      simp only [twoBlock,List.length_append]
      have := h.tge a; have := h.tge b; omega
    · intro a b
      obtain ⟨a',b',he,hx⟩ := h.together_next g true a b
      exact ⟨a',b',by simp at he; omega,hx⟩
  rintro ⟨B,hB⟩
  apply hh
  refine ⟨B,fun xs => ?_⟩
  have ht := hB (false :: (s ^^ z) :: xs)
  simp only [run,sweep,Bool.false_eq_true,ite_false,List.append_nil,
    h.together_step g,ite_true] at ht
  exact ht


theorem Setup.together_good (h : Setup P s) (g : Together P s z i m j v)
    (good : i+j+v = 0) : Realizes P (P 0) (atom false true) := by
  obtain ⟨rfl,rfl,rfl⟩ : i = 0 ∧ j = 0 ∧ v = 0 := by omega
  have zeroPair : Realizes P (twoBlock P 0 m 0) zero := by
    have states (xs : List Bool) : ∀ a b, a+b ≤ m →
        ∃ e f, e+f ≤ m ∧ run P (twoBlock P a m b) xs = twoBlock P e m f := by
      induction xs with
      | nil => exact fun a b h => ⟨a,b,h,rfl⟩
      | cons y xs ih =>
        intro a b hab
        obtain ⟨x,rfl⟩ : ∃ x, y = (s ^^ x) := ⟨s ^^ y,by simp⟩
        obtain ⟨e,f,hef,he⟩ := h.together_next g x a b
        rw [run,he]
        exact ih _ _ (by cases x <;> simp at hef <;> omega)
    refine ⟨⟨(twoBlock P m m m).length,fun xs => ?_⟩,fun xs => ?_⟩
    · obtain ⟨a,b,hab,hw⟩ := states xs 0 0 (by omega)
      rw [hw]
      simp only [twoBlock,List.length_append,h.tlen]
      have := Nat.mul_le_mul_right (P 1).length (show a ≤ m by omega)
      have := Nat.mul_le_mul_right (P 1).length (show b ≤ m by omega)
      omega
    · obtain ⟨a,b,_,hw⟩ := states xs 0 0 (by omega)
      rw [hw]
      simp only [twoBlock,parity_append,h.tpar,h.active]
      rfl
  refine realizes_iff.mpr ⟨h.active,?_⟩
  intro y
  obtain ⟨x,rfl⟩ : ∃ x, y = (s ^^ x) := ⟨s ^^ y,by simp⟩
  rw [h.together_step g]
  split
  · exact zeroPair
  · exact realizes_nil P

end ClockSpectra.EvenLower
