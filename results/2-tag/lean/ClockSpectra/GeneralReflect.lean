import ClockSpectra.GeneralReflectCriterion

/-!
# Executable recognition of the opposite-stripe adder branch

This is the complete case of Section 6.1 of the triangular appendix.
The table may have an arbitrary number and placement of erasing letters.
Only the ordered productive stripes and root parities matter.
-/
namespace ClockSpectra.Opposite

variable {α : Type} [DecidableEq α] {P : Table α} {X Y E : α}
  {s : Bool} {l u : Bool → Nat}

def reduced (E : α) (x : Bool) (w : List α) :=
  (stripe x w).filter (fun i => i != E)

def raw (P : Table α) (X Y E : α) (s : Bool) (l u : Bool → Nat) : Prop :=
  P E = [] ∧ parity (P Y) = true ∧
    (∀ x, reduced E (s ^^ x) (P Y) = if x then [Y] else []) ∧
    (∀ x, reduced E (s ^^ x) (P X) =
      List.replicate (l x) Y ++ X :: List.replicate (u x) Y)

instance (P : Table α) (X Y E : α) (s : Bool) (l u : Bool → Nat) :
    Decidable (raw P X Y E s l u) := by unfold raw; infer_instance

private theorem reduce_sweep (he : P E = []) (x : Bool) (w : List α) :
    sweep P x w = (reduced E x w).flatMap P := by
  rw [sweep_stripe,reduced]
  generalize stripe x w = v
  induction v with
  | nil => rfl
  | cons i v ih =>
    by_cases hi : i = E
    · subst i
      simp [he,ih]
    · simp [hi,ih]

theorem raw.profile (hr : raw P X Y E s l u) (cover : ∀ i, i = X ∨ i = Y ∨ i = E) :
    Profile P X Y E s l u := by
  obtain ⟨he,ho,hl,hu⟩ := hr
  refine ⟨cover,he,ho,fun x => ?_,fun x => ?_,?_⟩
  · rw [reduce_sweep he,hl]
    cases x <;> simp
  · rw [reduce_sweep he,hu]
    simp [block,shifts]
  · have bound (x : Bool) : l x + u x + 1 ≤ (stripe (s ^^ x) (P X)).length := by
      have hj : (reduced E (s ^^ x) (P X)).length ≤ (stripe (s ^^ x) (P X)).length :=
        List.length_filter_le _ _
      rw [hu] at hj
      simp at hj
      omega
    have h₀ := bound false
    have h₁ := bound true
    have lengths := stripe_lengths (P X)
    unfold letters
    cases s <;> simp at h₀ h₁ <;> omega

def before (P : Table α) (X E : α) (s x : Bool) : Nat :=
  ((reduced E (s ^^ x) (P X)).takeWhile (fun i => i != X)).length

def after (P : Table α) (X E : α) (s x : Bool) : Nat :=
  (reduced E (s ^^ x) (P X)).length - before P X E s x - 1

theorem raw.recover (hr : raw P X Y E s l u) (hne : X ≠ Y) :
    before P X E s = l ∧ after P X E s = u := by
  have aux (i j : Nat) : (List.replicate i Y ++ X :: List.replicate j Y).takeWhile
        (fun t => t != X) = List.replicate i Y := by
    induction i with
    | zero => simp
    | succ i ih => simp [List.replicate_succ,Ne.symm hne,ih]
  have hl : before P X E s = l := by
    funext x
    rw [before,hr.2.2.2,aux,List.length_replicate]
  refine ⟨hl,?_⟩
  funext x
  rw [after,hl,hr.2.2.2]
  simp


abbrev Role := Fin 3 × Fin 3 × Fin 3 × Bool

def roles : List Role :=
  [(0,1,2,false),(0,1,2,true),(1,0,2,false),(1,0,2,true),
   (0,2,1,false),(0,2,1,true),(2,0,1,false),(2,0,1,true),
   (1,2,0,false),(1,2,0,true),(2,1,0,false),(2,1,0,true)]

private def attempt (P : Table (Fin 3)) (role : Role) : Option Label :=
  let (X,Y,E,s) := role
  let l := before P X E s
  let u := after P X E s
  if raw P X Y E s l u then some (classOf (parity (P X)) l u) else none

def analyze (P : Table (Fin 3)) : Option Label := roles.findSome? (attempt P)

theorem analyze_complete {P : Table (Fin 3)} {X Y E : Fin 3}
    (cover : ∀ i, i = X ∨ i = Y ∨ i = E) (hr : raw P X Y E s l u) :
    ∃ c, analyze P = some c := by
  have aux : (X,Y,E,s) ∈ roles ∧ X ≠ Y :=
    (by decide : ∀ X Y E : Fin 3, ∀ s : Bool, (∀ i, i = X ∨ i = Y ∨ i = E) →
      (X,Y,E,s) ∈ roles ∧ X ≠ Y) X Y E s cover
  obtain ⟨hl,hu⟩ := hr.recover aux.2
  unfold analyze
  cases he : roles.findSome? (attempt P) with
  | some c => exact ⟨c,rfl⟩
  | none =>
    have ht := List.findSome?_eq_none_iff.mp he _ aux.1
    simp [attempt,hl,hu,hr] at ht

theorem analyze_sound {P : Table (Fin 3)} {c : Label} (h : analyze P = some c) :
    HasClass P c ∧ ∀ L, 3 ≤ L → (∀ i, (P i).length ≤ L) →
      ∀ m, spectrum P m → ∃ k, k ≤ 2*L-3 ∧ ProgramLength P m k := by
  obtain ⟨pre,⟨X,Y,E,s⟩,post,hroles,hc,_⟩ := List.findSome?_eq_some_iff.mp h
  have hm : (X,Y,E,s) ∈ roles := by rw [hroles]; simp
  have cover : ∀ i, i = X ∨ i = Y ∨ i = E :=
    (by decide : ∀ X Y E : Fin 3, ∀ s : Bool, (X,Y,E,s) ∈ roles →
      ∀ i, i = X ∨ i = Y ∨ i = E) X Y E s hm
  simp only [attempt] at hc
  split at hc
  next hr =>
    cases hc
    have hp := raw.profile hr cover
    exact ⟨hp.exact_class,fun _ hl hb _ h => hp.cost_upper hl (hb _) h⟩
  next => contradiction

end ClockSpectra.Opposite
