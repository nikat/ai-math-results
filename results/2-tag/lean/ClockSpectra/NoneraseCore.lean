import ClockSpectra.NoneraseProjection

/-! For a table with rules of length one or two, a nonzero spectrum
forces a nonempty closed set of length-two productions. -/
namespace ClockSpectra.NonErase
variable {α : Type} {P : Table α} {w : List α}

theorem cap_sum (hc : ∀ i, (P i).length ≤ 2) (u : List α) :
    (u.flatMap P).length ≤ 2*u.length ∧
    (2*u.length ≤ (u.flatMap P).length → ∀ i ∈ u, (P i).length = 2) := by
  induction u with
  | nil => simp
  | cons i u ih =>
    have hi := hc i
    obtain ⟨hu,he⟩ := ih
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    refine ⟨by omega, fun h j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl|hm
    · omega
    · exact he (by omega) j hm

theorem coverage {i j : α} (hi : i ∈ w) (hj : j ∈ P i) :
    j ∈ sweep P false w ∨ j ∈ sweep P true w := by
  induction w with
  | nil => simp at hi
  | cons k w ih =>
    simp only [sweep,Bool.false_eq_true,ite_false,ite_true,List.mem_append]
    rcases List.mem_cons.mp hi with rfl|hi
    · exact .inl (.inl hj)
    · rcases ih hi with h|h
      · exact .inr h
      · exact .inl (.inr h)

theorem minimal_core (hn : ∀ i, P i ≠ []) (hc : ∀ i, (P i).length ≤ 2)
    (hp : spectrum P pulse) :
    ∃ S : α → Prop, (∃ i, S i) ∧
      ∀ i, S i → (P i).length = 2 ∧ ∀ j ∈ P i, S j := by
  let good (k : Nat) := ∃ u, u ≠ [] ∧ Realizes P u zero ∧ u.length = k
  have start : ∃ k, good k := by
    obtain ⟨w,hw⟩ := hp
    have := Binary.pulse_word hw
    refine ⟨_,sweep P false w,?_,realizes_step hw false,rfl⟩
    cases w with
    | nil => contradiction
    | cons i w => simp [sweep,hn]
  obtain ⟨k,⟨v,hv,ht,hk⟩,hmin⟩ := minimum_exists start
  let S := fun i => ∃ u, u ≠ [] ∧ Realizes P u zero ∧ u.length = k ∧ i ∈ u
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ hv
  refine ⟨S,⟨i,v,hv,ht,hk,hi⟩,?_⟩
  rintro j ⟨w,hw,hq,hl,hj⟩
  have ha : parity w = false := hq.2 []
  have nonempty (x : Bool) : sweep P x w ≠ [] := by
    cases w with
    | nil => contradiction
    | cons a u =>
      cases x with
      | false => simp [sweep,hn]
      | true =>
        cases u with
        | nil => simp at ha
        | cons b u => simp [sweep,hn]
  have ge (x : Bool) : k ≤ (sweep P x w).length :=
    hmin _ ⟨_,nonempty x,realizes_step hq x,rfl⟩
  have h₀ := ge false
  have h₁ := ge true
  have := Binary.split_len P w
  obtain ⟨hu,he⟩ := cap_sum hc w
  refine ⟨he (by omega) j hj,?_⟩
  intro a ha
  rcases coverage hj ha with h|h
  · exact ⟨_,nonempty false,realizes_step hq false,by omega,h⟩
  · exact ⟨_,nonempty true,realizes_step hq true,by omega,h⟩

theorem core_zero {S : α → Prop} (hs : ∀ i, S i → (P i).length = 2 ∧ ∀ j ∈ P i, S j)
    {i : α} (hi : S i) : Realizes P (P i) zero := by
  have aux (u : List α) (hu : u.length = 2) (ht : ∀ j ∈ u, S j)
      (xs : List Bool) : (run P u xs).length = 2 := by
    induction xs generalizing u with
    | nil => exact hu
    | cons x xs ih =>
      obtain ⟨a,b,rfl⟩ : ∃ a b, u = [a,b] := by
        match u with
        | [] | [_] | _::_::_::_ => simp at hu
        | [a,b] => exact ⟨a,b,rfl⟩
      have ha := hs a (ht a (by simp))
      have hb := hs b (ht b (by simp))
      cases x <;> simp only [run,sweep,Bool.false_eq_true,ite_true,ite_false,List.append_nil]
      · exact ih _ ha.1 ha.2
      · exact ih _ hb.1 hb.2
  have hl := aux _ (hs i hi).1 (hs i hi).2
  exact ⟨⟨2,fun xs => Nat.le_of_eq (hl xs)⟩,fun xs => by simp [parity,hl,zero]⟩

end ClockSpectra.NonErase
