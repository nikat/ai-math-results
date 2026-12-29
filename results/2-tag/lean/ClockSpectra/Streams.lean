import ClockSpectra.Model

/-! Equivalence with the infinite stream formulation and restriction to subalphabets. -/
namespace ClockSpectra
variable {α β : Type} {P : Table α} {w : List α} {m : Mask}

/-- The first n bits in chronological order. -/
def history (p : Mask) (n : Nat) : List Bool := List.ofFn fun i : Fin n => p i

@[simp] theorem history_length (p : Mask) (n : Nat) : (history p n).length = n :=
  List.length_ofFn

theorem history_complete (xs : List Bool) : ∃ p, history p xs.length = xs := by
  refine ⟨fun n => xs[n]?.getD false, List.ext_getElem (history_length _ _) ?_⟩
  intro i hi h
  simp [history]

def action (P : Table α) (w : List α) (p : Mask) : Mask :=
  fun n => p n ^^ parity (run P w (history p n))

theorem stream_iff :
    Realizes P w m ↔
    (∃ B, ∀ (p : Mask) (n : Nat), (run P w (history p n)).length ≤ B) ∧
    ∀ p, action P w p = add p m := by
  constructor
  · rintro ⟨⟨B,hb⟩,ht⟩
    refine ⟨⟨B,fun _ _ => hb _⟩,fun p => ?_⟩
    funext n
    rw [action,add,ht (history p n),history_length]
  · rintro ⟨⟨B,hb⟩,ht⟩
    refine ⟨⟨B,fun xs => ?_⟩,fun xs => ?_⟩
    · obtain ⟨p,h⟩ := history_complete xs
      simpa only [h] using hb p xs.length
    · obtain ⟨p,h⟩ := history_complete xs
      simpa [action,add,h] using congrFun (ht p) xs.length

theorem run_history (P : Table α) (w : List α) (p : Mask) (n : Nat) :
    run P w (history p (n+1)) = run P (sweep P (p 0) w) (history (shift p) n) := by
  unfold history
  rw [List.ofFn_succ]
  rfl

theorem history_feed (P : Table α) (w : List α) (p : Mask) (n : Nat) :
    history (action P w p) n = feed P w (history p n) := by
  induction n generalizing w p with
  | zero => rfl
  | succ n ih =>
    have step : shift (action P w p) = action P (sweep P (p 0) w) (shift p) := by
      funext j
      simp only [shift, action, run_history]
    have split (q : Mask) : history q (n+1) = q 0 :: history (shift q) n := by
      unfold history
      rw [List.ofFn_succ]
      rfl
    rw [split,split,step,ih,feed]
    rfl

theorem action_append (P : Table α) (u v : List α) (p : Mask) :
    action P (u ++ v) p = action P v (action P u p) := by
  funext n
  change (p n ^^ parity (run P (u ++ v) (history p n))) =
    ((p n ^^ parity (run P u (history p n))) ^^ parity (run P v (history (action P u p) n)))
  rw [history_feed,run_append,parity_append,Bool.xor_assoc]

theorem bounded_letters : Bounded P w ↔ ∀ i ∈ w, Bounded P [i] := by
  induction w with
  | nil => exact iff_of_true (realizes_nil P).1 (by simp)
  | cons i w ih =>
    change Bounded P ([i] ++ w) ↔ _
    rw [bounded_append, ih]
    simp

theorem bounded_closed {i j : α} (hi : Bounded P [i]) (hj : j ∈ P i) : Bounded P [j] := by
  obtain ⟨B,h⟩ := hi
  have hp : Bounded P (P i) := by
    refine ⟨B,fun xs => ?_⟩
    simpa [run,sweep] using h (false :: xs)
  exact bounded_letters.mp hp j hj

/-- Duplicating letters along a surjective map that commutes with productions
preserves the entire spectrum and the lengths of all witnesses. -/
theorem run_map {Q : Table β} (f : α → β) (h : ∀ i, (P i).map f = Q (f i))
    (w : List α) (xs : List Bool) :
    (run P w xs).map f = run Q (w.map f) xs := by
  have aux (u : List α) (x : Bool) : (sweep P x u).map f = sweep Q x (u.map f) := by
    induction u generalizing x with
    | nil => rfl
    | cons i u ih => cases x <;> simp [sweep,h,ih]
  induction xs generalizing w with
  | nil => rfl
  | cons x xs ih => rw [run,run,ih,aux]

theorem realizes_map {Q : Table β} (f : α → β) (h : ∀ i, (P i).map f = Q (f i)) :
    Realizes Q (w.map f) m ↔ Realizes P w m := by
  simp only [Realizes, Bounded, Translates, ← run_map f h, parity, List.length_map]

theorem spectrum_retract {Q : Table β} (f : α → β) (g : β → α)
    (hg : ∀ i, f (g i) = i) (h : ∀ i, (P i).map f = Q (f i)) :
    spectrum P = spectrum Q := by
  funext u
  apply propext
  constructor
  · rintro ⟨w,hw⟩
    exact ⟨_, (realizes_map f h).mpr hw⟩
  · rintro ⟨w,hw⟩
    refine ⟨w.map g, (realizes_map f h).mp ?_⟩
    simpa [List.map_map,Function.comp_def,hg] using hw

end ClockSpectra
