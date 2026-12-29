import ClockSpectra.TerminalBase
import ClockSpectra.PruneCost

/-! Single-index sink actions. -/
namespace ClockSpectra.Terminal
open Profile
variable {P : Rules} {i j : Fin 3} {ν : Bool} {w : L}

def pow (w : L) (n : Nat) : L := (List.replicate n w).flatten
@[simp] theorem pow_nil (w : L) : pow w 0 = [] := rfl
@[simp] theorem pow_succ (w : L) (n : Nat) : pow w (n+1) = w ++ pow w n := by
  simp only [pow,List.replicate_succ,List.flatten_cons]
@[simp] theorem pow_one (w : L) : pow w 1 = w := by simp
theorem pow_add (w : L) (m n : Nat) : pow w (m+n) = pow w m ++ pow w n := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,pow_succ,ih,pow_succ,List.append_assoc]

theorem stripe_sub (v : L) (x : Bool) (a) (h : a ∈ stripe x v) : a ∈ v := by
  have := Binary.count_stripe a v
  have hz := List.count_pos_iff.mpr h
  exact List.count_pos_iff.mp (by cases x <;> omega)

def Only (j : Fin 3) (w : L) := ∀ i ∈ w, i = j ∨ i = 2

theorem expanded (he : P 2 = []) (h : Only j w) : w.flatMap P = pow (P j) (w.count j) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hi := ih (fun a ha => h a (by simp [ha]))
    rw [List.flatMap_cons,hi]
    by_cases e : i = j
    · rw [e,List.count_cons_self,pow_succ]
    · rw [(h i (by simp)).resolve_left e,he,List.nil_append] at *
      simp_all

theorem section_pow (he : P 2 = []) (h : Only j w) (x) :
    sweep P x w = pow (P j) ((stripe x w).count j) := by
  rw [sweep_stripe]
  exact expanded he (fun a ha => h a (stripe_sub w x a ha))

theorem pow_atom {a : Bool} (h : Realizes P w (atom ν a)) (n : Nat) :
    Realizes P (pow w n) (atom ν (a && decide (n%2=1))) := by
  induction n with
  | zero => simp [atom_false,realizes_nil]
  | succ n ih =>
    have ht := realizes_add h ih
    rw [atom_sum] at ht
    have eq : (a ^^ (a && decide (n%2=1))) = (a && decide ((n+1)%2=1)) := by
      cases a
      · rfl
      · apply Bool.eq_iff_iff.mpr; simp; omega
    rw [eq] at ht
    rw [pow_succ]
    exact ht

def deleted (P : Rules) (i : Fin 3) := Binary.binary (Prune.delete P i)

theorem deleted_case (he : P 2 = []) (h : ¬Bounded P [i]) :
    Settled P (deleted P i) 9 := by
  have hc := Prune.binary_reduction h
  refine ⟨hc,fun m hm => ?_⟩
  obtain ⟨k,hk,hw⟩ := Prune.delete_cost h he ((hc m).mpr hm)
  exact ⟨k,by omega,hw⟩

theorem doubling (h0 : parity (P j) = false)
    (hne : 0 < (P j).length) (x) (h : sweep P x (P j) = pow (P j) 2) :
    ¬Bounded P [j] := by
  have aux (k) : sweep P x (pow (P j) k) = pow (P j) (k+k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ,sweep_append,h,h0,Bool.xor_false,ih,← pow_add]
      congr 1; omega
  have len (k) : k ≤ (pow (P j) k).length := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,List.length_append]; omega
  rintro ⟨M,hM⟩
  suffices ∀ t k, 0 < k → M < k + t → (∀ xs, (run P (pow (P j) k) xs).length ≤ M) → False by
    apply this M 1 (by decide) (by omega)
    intro xs
    simpa [run,sweep] using hM (false :: xs)
  intro t
  induction t with
  | zero =>
    intro k hk h hb
    have hh : (pow (P j) k).length ≤ M := hb []
    have := len k
    omega
  | succ t ih =>
    intro k hk h hb
    exact ih (k+k) (by omega) (by omega) (fun xs => by rw [← aux]; exact hb (x :: xs))

inductive Status where
  | dead | silent | turn | flip (ν : Bool)
  deriving DecidableEq, Repr

def status (w : L) (j : Fin 3) : Status :=
  let count := w.count j
  let split := (stripe false w).count j == 1
  if count > 2 then .dead
  else if parity w then
    if count = 1 then .turn else .flip (count == 2 && split)
  else if count = 2 ∧ split = false then .dead else .silent

def Status.Spec (P : Rules) (j : Fin 3) : Status → Prop
  | .dead => ¬Bounded P [j]
  | .silent => Realizes P (P j) zero
  | .turn => parity (P j) = true ∧ (P j).count j = 1
  | .flip ν => Realizes P (P j) (atom ν true)


theorem status_correct (he : P 2 = []) (ho : Only j (P j)) :
    Status.Spec P j (status (P j) j) := by
  have hs := section_pow he ho
  have hc := Binary.count_stripe j (P j)
  unfold status
  dsimp only
  split
  next ht => exact fun h => Nat.not_lt_of_le (Prune.diagonal_le h) ht
  next ht =>
    split
    next hp =>
      split
      next h1 => exact ⟨hp,h1⟩
      next h1 =>
        by_cases hz : (P j).count j = 0
        · simp only [hz,Status.Spec]
          refine realizes_iff.mpr ⟨hp,fun x => ?_⟩
          rw [hs,show (stripe x (P j)).count j = 0 by cases x <;> omega]
          exact realizes_nil P
        have h2 : (P j).count j = 2 := by omega
        by_cases hd : (stripe false (P j)).count j = 1
        · simp [hd,h2,Status.Spec]
          apply Binary.stable
          · intro x
            rw [hs,show (stripe x (P j)).count j = 1 by cases x <;> omega,pow_one]
          · intro i; rw [hp]; cases i <;> rfl
        · simp [beq_eq_false_iff_ne.mpr hd,h2,Status.Spec]
          have hdbl (x) : sweep P x (P j ++ P j) = P j ++ P j := by
            rw [sweep_append,hp,hs,hs,← pow_add]
            rw [show (stripe x (P j)).count j + (stripe (x ^^ true) (P j)).count j = 2 by
              cases x <;> simp <;> omega]
            simp
          have hz : Realizes P (P j ++ P j) zero :=
            Binary.stable _ hdbl _ (fun i => by simp [zero,parity_append])
          refine realizes_iff.mpr ⟨hp,fun x => ?_⟩
          rw [hs]
          rcases (show (stripe x (P j)).count j = 0 ∨ (stripe x (P j)).count j = 2 by
            cases x <;> omega) with hx|hx
          · rw [hx]; exact realizes_nil P
          · rw [hx]; change Realizes P _ zero; simpa using hz
    next hp =>
      have heven := Bool.eq_false_iff.mpr hp
      split
      next hd =>
        simp only [beq_eq_false_iff_ne] at hd
        obtain ⟨x,hx⟩ : ∃ x, (stripe x (P j)).count j = 2 := by
          by_cases hh : (stripe false (P j)).count j = 2
          · exact ⟨false,hh⟩
          · exact ⟨true,by omega⟩
        apply doubling heven _ x
        · rw [hs,hx]
        · have := List.count_le_length (l := P j) (a := j)
          omega
      next hd =>
        simp only [beq_eq_false_iff_ne] at hd
        have stay (xs : List Bool) : run P (P j) xs = [] ∨ run P (P j) xs = P j := by
          induction xs with
          | nil => exact .inr rfl
          | cons x xs ih =>
            rw [run,hs]
            rcases (show (stripe x (P j)).count j = 0 ∨ (stripe x (P j)).count j = 1 by
              cases x <;> omega) with hx|hx
            · simp [hx]
            · simpa [hx] using ih
        refine ⟨⟨(P j).length,fun xs => ?_⟩,fun xs => ?_⟩
        · rcases stay xs with hx|hx <;> simp [hx]
        · rcases stay xs with hx|hx <;> simp [zero,hx,heven]

end ClockSpectra.Terminal
