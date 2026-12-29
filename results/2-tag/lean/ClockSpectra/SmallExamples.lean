import ClockSpectra.Interleaving

/-!
# Sharp lower examples at rule caps one and two

Write A = 0, B = 1, E = 2. Both token products below have the same
successor [E] on either stripe. The root flip distinguishes their masks.
These two bits also suffice to exclude every shorter product.
-/

namespace ClockSpectra.SmallExamples

def one : Table (Fin 3)
  | 0 => [1]
  | 1 => [2]
  | 2 => []

def two : Table (Fin 3)
  | 0 => [2]
  | 1 => [0,2]
  | 2 => []

variable {P : Table (Fin 3)} {b : Bool}

private theorem witness (he : P 2 = []) {w : List (Fin 3)} (hp : parity w = b)
    (hs : ∀ x, sweep P x w = [2]) : Realizes P w (prepend b pulse) := by
  have h : Realizes P [2] pulse := by
    refine realizes_iff.mpr ⟨rfl, ?_⟩
    intro x
    cases x <;> simp [sweep,he] <;> exact realizes_nil P
  exact realizes_iff.mpr ⟨hp,fun x => by rw [hs]; exact h⟩

theorem witness_one : Realizes one ([0,0,1].flatMap one) (prepend true pulse) :=
  witness rfl (by decide) (by intro x; cases x <;> rfl)

theorem witness_two : Realizes two ([0,1,0,1].flatMap two) (prepend false pulse) :=
  witness rfl (by decide) (by intro x; cases x <;> rfl)

/-- Failure at the root or at one of the two possible second flips. -/
private def miss (P : Table (Fin 3)) (b : Bool) (u : List (Fin 3)) : Bool :=
  let w := u.flatMap P
  !((parity w == b) && parity (sweep P false w) && parity (sweep P true w))

/-- Check all extensions to depth n, including the current word.
    E is an ordinary index in this enumeration. -/
private def excludes (P : Table (Fin 3)) (b : Bool) : Nat → List (Fin 3) → Bool
  | 0, u => miss P b u
  | n+1, u => miss P b u &&
    excludes P b n (0 :: u) && excludes P b n (1 :: u) && excludes P b n (2 :: u)

private theorem excludes_sound {n : Nat} {u : List (Fin 3)}
    (h : excludes P b n u = true) (v : List (Fin 3)) (hv : v.length ≤ n) :
    miss P b (v.reverse ++ u) = true := by
  induction n generalizing u v with
  | zero =>
    have hv' : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst v
    exact h
  | succ n ih =>
    rw [excludes] at h
    simp only [Bool.and_eq_true] at h
    cases v with
    | nil => exact h.1.1.1
    | cons i v =>
      rw [List.reverse_cons,List.append_assoc]
      have hi : excludes P b n (i :: u) = true := by
        rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl
        · exact h.1.1.2
        · exact h.1.2
        · exact h.2
      exact ih hi v (by simpa using hv)

private theorem lower {n k : Nat} (h : excludes P b n [] = true)
    (hk : TokenLength P (prepend b pulse) k) : n + 1 ≤ k := by
  obtain ⟨w,rfl,hw⟩ := hk
  apply Classical.byContradiction
  intro hlt
  have he := excludes_sound h w.reverse (by rw [List.length_reverse]; omega)
  rw [List.reverse_reverse,List.append_nil,miss] at he
  have h₀ : parity (w.flatMap P) = b := hw.2 []
  have h₁ (x) : parity (sweep P x (w.flatMap P)) = true := hw.2 [x]
  simp [h₀,h₁] at he

theorem token_minimum_one : Minimum (TokenLength one (prepend true pulse)) 3 :=
  ⟨⟨[0,0,1],rfl,witness_one⟩,fun _ hk => lower (n := 2) (by decide) hk⟩

theorem token_minimum_two : Minimum (TokenLength two (prepend false pulse)) 4 :=
  ⟨⟨[0,1,0,1],rfl,witness_two⟩,fun _ hk => lower (n := 3) (by decide) hk⟩

theorem minimum7 : ∃ m, Minimum (ProgramLength one m) 7 :=
  ⟨prepend true (prepend true pulse),
    (minimum_with_eraser (P := one) (e := 2) rfl _ _ _).mpr ⟨3,rfl,token_minimum_one⟩⟩

theorem minimum9 : ∃ m, Minimum (ProgramLength two m) 9 :=
  ⟨prepend true (prepend false pulse),
    (minimum_with_eraser (P := two) (e := 2) rfl _ _ _).mpr ⟨4,rfl,token_minimum_two⟩⟩

end ClockSpectra.SmallExamples
