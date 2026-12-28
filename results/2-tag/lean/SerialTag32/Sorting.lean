import SerialTag32.Source

/-! One left-to-right comparison pass on a track. Positions containing
'none' move left, and the relative order of the payload never changes.
Use Unit payloads for the independent mark track. -/
namespace SerialTag32
namespace Sorting

variable {α : Type}

def contents : List (Option α) → List α
  | [] => []
  | none :: xs => contents xs
  | some x :: xs => x :: contents xs

def holes : List (Option α) → Nat
  | [] => 0
  | none :: xs => holes xs + 1
  | some _ :: xs => holes xs

def carry (x : α) : List (Option α) → List (Option α)
  | [] => [some x]
  | none :: xs => none :: carry x xs
  | some y :: xs => some x :: carry y xs

def sweep : List (Option α) → List (Option α)
  | [] => []
  | none :: xs => none :: sweep xs
  | some x :: xs => carry x xs

/-- Number of occupied predecessors of the last hole, or zero. -/
def depth : List (Option α) → Nat
  | [] => 0
  | none :: xs => depth xs
  | some _ :: xs => if holes xs = 0 then 0 else depth xs + 1

theorem count (xs : List (Option α)) :
    holes xs + (contents xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [holes,contents] <;> omega

theorem held (xs : List (Option α)) (x : α) :
    contents (carry x xs) = x :: contents xs ∧
    holes (carry x xs) = holes xs ∧ depth (carry x xs) = depth xs := by
  induction xs generalizing x with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons hd xs ih =>
    cases hd with
    | none => simp [carry,contents,holes,depth,(ih x).1,(ih x).2.1,(ih x).2.2]
    | some y => simp [carry,contents,holes,depth,(ih y).1,(ih y).2.1,(ih y).2.2]

theorem solid (xs : List (Option α)) (h : holes xs = 0) : depth xs = 0 := by
  cases xs with
  | nil => rfl
  | cons x xs => cases x <;> simp [holes,depth] at h ⊢ <;> simp [h]

theorem pass (xs : List (Option α)) :
    contents (sweep xs) = contents xs ∧ holes (sweep xs) = holes xs ∧
    depth (sweep xs) = depth xs - 1 := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons x xs ih =>
    cases x with
    | none => simp [sweep,contents,holes,depth,ih.1,ih.2.1,ih.2.2]
    | some x =>
      obtain ⟨a,b,c⟩ := held xs x
      simp only [sweep,contents,holes,depth,a,b,c,true_and]
      split
      · next h => exact solid _ h
      · omega

theorem bound (xs : List (Option α)) : depth xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => cases x <;> simp [depth] <;> first | omega | split <;> omega

def normal (xs : List (Option α)) :=
  List.replicate (holes xs) none ++ (contents xs).map some

theorem sorted (xs : List (Option α)) (h : depth xs = 0) : xs = normal xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | none =>
      have eq := ih h
      simpa only [normal,holes,contents,List.replicate_succ,List.cons_append,
        List.cons.injEq,true_and] using congrArg (none :: ·) eq
    | some x =>
      have e : holes xs = 0 := by
        rw [depth] at h
        split at h <;> omega
      have eq := ih (solid xs e)
      simpa [normal,holes,contents,e] using congrArg (some x :: ·) eq

theorem fixed (xs : List (Option α)) : sweep xs = xs ↔ depth xs = 0 := by
  obtain ⟨a,b,c⟩ := pass xs
  constructor
  · intro e; rw [e] at c; omega
  · intro e
    have eq : normal (sweep xs) = normal xs := by simp only [normal,a,b]
    exact (sorted _ (by omega)).trans (eq.trans (sorted _ e).symm)

def rounds : Nat → List (Option α) → List (Option α)
  | 0, xs => xs
  | n+1, xs => rounds n (sweep xs)

theorem compact (xs : List (Option α)) (n : Nat) (h : depth xs ≤ n) :
    rounds n xs = normal xs := by
  induction n generalizing xs with
  | zero => exact sorted xs (by omega)
  | succ n ih =>
    obtain ⟨a,b,c⟩ := pass xs
    rw [rounds,ih _ (by omega)]
    simp only [normal,a,b]

theorem both (xs : List (Option α)) (ms : List (Option Unit))
    (h : xs.length = ms.length) :
    rounds xs.length xs = normal xs ∧ rounds xs.length ms = normal ms :=
  ⟨compact _ _ (bound xs), compact _ _ (h.symm ▸ bound ms)⟩

end Sorting
end SerialTag32
