import BeeperPA.Spec

/-!
Both literal transition tables, the file and parser equations, and local execution.
The noMarkDelta table deletes exactly the (22, false) arm of Guard25.
Adapted from Mira-Cult, Machine26Stair/Table.lean.
-/

set_option autoImplicit false

namespace Guard

open BeeperPA

private abbrev trL0 (q : Nat) : Spec.Trans := { write := false, dir := .L, next := some q }
private abbrev trL1 (q : Nat) : Spec.Trans := { write := true,  dir := .L, next := some q }
private abbrev trR0 (q : Nat) : Spec.Trans := { write := false, dir := .R, next := some q }
private abbrev trR1 (q : Nat) : Spec.Trans := { write := true,  dir := .R, next := some q }

def M25 : Spec.Machine :=
  { entry := 22
    table :=
      [ (trL0 1, trL1 2)
      , (trL1 0, trL1 15)
      , (trL1 19, trL0 8)
      , (trR0 4, trR1 4)
      , (trL1 5, trR1 3)
      , (trL0 19, trL1 2)
      , (trL0 23, trL1 23)
      , (trR0 23, trR1 11)
      , (trL0 9, trL1 21)
      , (trL1 8, trL1 8)
      , (trR1 11, trR1 22)
      , (trR1 3, trR0 12)
      , (trR0 11, trL1 16)
      , (trR0 13, trR0 14)
      , (trL0 14, trL1 1)
      , (trL0 16, trR1 20)
      , (trR1 17, trL1 15)
      , (trR0 18, trR1 13)
      , (trR0 17, trR1 17)
      , (trR1 22, trL0 6)
      , (trR0 15, trR1 20)
      , (trL0 7, trL1 8)
      , (trR1 23, trR0 10)
      , (trR0 24, trL1 6)
      , (trR1 4, trL0 21) ] }

theorem m25_entry : M25.entry = 22 := rfl
theorem m25_numStates : M25.table.length = 25 := rfl

def M26 : Spec.Machine :=
  { entry := 22
    table :=
      [ (trL0 1, trL1 2)
      , (trL1 0, trL1 15)
      , (trL1 19, trL0 8)
      , (trR0 4, trR1 4)
      , (trL1 5, trR1 3)
      , (trL0 19, trL1 2)
      , (trL0 23, trL1 23)
      , (trR0 23, trR1 11)
      , (trL0 9, trL1 21)
      , (trL1 8, trL1 8)
      , (trR1 11, trR1 22)
      , (trR1 3, trR0 12)
      , (trR0 11, trL1 16)
      , (trR0 13, trR0 14)
      , (trL0 14, trL1 1)
      , (trL0 16, trR1 20)
      , (trR1 17, trL1 15)
      , (trR0 18, trR1 13)
      , (trR0 17, trR1 17)
      , (trR1 22, trL0 6)
      , (trR0 15, trR1 20)
      , (trL0 7, trL1 8)
      , (trR1 25, trR0 10)
      , (trR0 24, trL1 6)
      , (trR1 4, trL0 21)
      , (trR0 24, trL1 6) ] }

theorem m26_entry : M26.entry = 22 := rfl
theorem m26_numStates : M26.table.length = 26 := rfl


section
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem parse_machine25 : Spec.parseMachine (include_str "../Guard25.tm") = some M25 := by
  decide +kernel

theorem parse_machine26 : Spec.parseMachine (include_str "../Guard26.tm") = some M26 := by
  decide +kernel
end

def qMark25 : Nat := 22
def symMark25 : Bool := false

def runFrom (M : Spec.Machine) : Nat → Spec.Config → Spec.Config
  | 0, c     => c
  | n + 1, c => runFrom M n (Spec.step M c)

@[simp] theorem runFrom_zero (M : Spec.Machine) (c : Spec.Config) :
    runFrom M 0 c = c := rfl

@[simp] theorem runFrom_succ (M : Spec.Machine) (n : Nat) (c : Spec.Config) :
    runFrom M (n + 1) c = runFrom M n (Spec.step M c) := rfl

theorem runFrom_step_comm (M : Spec.Machine) : (n : Nat) → (c : Spec.Config) →
    runFrom M n (Spec.step M c) = Spec.step M (runFrom M n c)
  | 0, _     => rfl
  | n + 1, c => runFrom_step_comm M n (Spec.step M c)

theorem runFrom_add (M : Spec.Machine) : (m n : Nat) → (c : Spec.Config) →
    runFrom M (m + n) c = runFrom M n (runFrom M m c)
  | 0, _, _     => by simp
  | m + 1, n, c => by
    have : m + 1 + n = (m + n) + 1 := by omega
    rw [this, runFrom_succ, runFrom_succ, runFrom_add M m n (Spec.step M c)]

theorem run_eq_runFrom (M : Spec.Machine) : (t : Nat) →
    Spec.run M t = runFrom M t (Spec.initConfig M)
  | 0     => rfl
  | t + 1 => by
    simp only [Spec.run, run_eq_runFrom M t, ← runFrom_step_comm]
    rfl

theorem run_add (M : Spec.Machine) (t dt : Nat) :
    Spec.run M (t + dt) = runFrom M dt (Spec.run M t) := by
  rw [run_eq_runFrom M (t + dt), run_eq_runFrom M t, runFrom_add]

def delta (M : Spec.Machine) (q : Nat) (x : Bool) : Option Spec.Trans :=
  match Spec.lookupRow M.table q with
  | none            => none
  | some (tr0, tr1) => some (if x then tr1 else tr0)

def noMarkDelta (q : Nat) (x : Bool) : Option Spec.Trans :=
  if q = 22 ∧ x = false then none
  else delta M25 q x

theorem noMarkDelta_sound (q : Nat) (x : Bool) (tr : Spec.Trans)
    (h : noMarkDelta q x = some tr) : delta M25 q x = some tr := by
  unfold noMarkDelta at h
  split at h
  · nomatch h
  · exact h

private theorem lookupRow_none_of_ge : (T : Spec.Table) → (q : Nat) → T.length ≤ q →
    Spec.lookupRow T q = none
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: rs, q + 1, hle => lookupRow_none_of_ge rs q (by simp at hle; omega)

private theorem all_range_true {p : Nat → Bool} : (n : Nat) →
    (List.range n).all p = true → ∀ q, q < n → p q = true
  | 0, _, _, hq => nomatch hq
  | n + 1, hall, q, hq => by
    rw [List.range_succ, List.all_append] at hall
    simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hall
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | rfl
    · exact all_range_true n hall.1 q hlt
    · exact hall.2

private def checkArmSafe (q : Nat) (x : Bool) : Bool :=
  match noMarkDelta q x with
  | none => true
  | some tr =>
    decide (q < 25) && !(decide (q = 22) && !x) &&
      match tr.next with
      | some q' => decide (q' < 25)
      | none => false

private def checkAllSafe : Bool :=
  (List.range 25).all (fun q => checkArmSafe q false && checkArmSafe q true)

theorem noMarkDelta_safe (q : Nat) (x : Bool) (tr : Spec.Trans)
    (h : noMarkDelta q x = some tr) :
    q < 25 ∧ ¬ (q = 22 ∧ x = false) ∧ ∃ q', tr.next = some q' ∧ q' < 25 := by
  have hlt : q < 25 := by
    rcases Nat.lt_or_ge q 25 with hlt | hge
    · exact hlt
    · have hnone : Spec.lookupRow M25.table q = none :=
        lookupRow_none_of_ge M25.table q (by rw [m25_numStates]; exact hge)
      unfold noMarkDelta delta at h
      split at h
      · nomatch h
      · rw [hnone] at h; nomatch h
  have hchk : checkAllSafe = true := by decide
  have harm := all_range_true 25 hchk q hlt
  simp only [Bool.and_eq_true] at harm
  have hx : checkArmSafe q x = true := by
    cases x
    · exact harm.1
    · exact harm.2
  unfold checkArmSafe at hx
  rw [h] at hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_false'] at hx
  rcases hx with ⟨⟨_, hne⟩, hnext⟩
  refine ⟨hlt, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    cases hne with
    | inl h11 => exact h11 rfl
    | inr hx1 => cases hx1
  · cases hnxt : tr.next with
    | none => rw [hnxt] at hnext; nomatch hnext
    | some q' =>
      rw [hnxt, decide_eq_true_eq] at hnext
      exact ⟨q', rfl, hnext⟩

theorem filter_blank_nil : (L : List Int) →
    L.filter (fun (_ : Int) => false) = []
  | []      => rfl
  | _ :: xs => filter_blank_nil xs

theorem filter_update_length_le : (L : List Int) → L.Nodup →
    (f : Int → Bool) → (h : Int) → (v : Bool) →
    (L.filter (fun p => if p = h then v else f p)).length ≤ (L.filter f).length + 1
  | [], _, _, _, _ => by simp
  | x :: xs, hnd, f, h, v => by
    have ⟨hx_not_mem, hnd_xs⟩ := List.nodup_cons.mp hnd
    by_cases hxh : x = h
    · subst hxh
      have heq_xs : xs.filter (fun p => if p = x then v else f p) = xs.filter f := by
        apply List.filter_congr
        intro p hp
        have hne : p ≠ x := fun heq => hx_not_mem (heq ▸ hp)
        simp [hne]
      simp only [List.filter_cons, ↓reduceIte, heq_xs]
      cases v <;> cases f x <;> simp <;> omega
    · have ih := filter_update_length_le xs hnd_xs f h v
      simp only [List.filter_cons, hxh, ↓reduceIte]
      cases f x <;> simp <;> omega

theorem filter_step_tape_le (M : Spec.Machine) {L : List Int} (hnd : L.Nodup) (c : Spec.Config) :
    (L.filter (Spec.step M c).tape).length ≤ (L.filter c.tape).length + 1 := by
  rcases c with ⟨none | q, hd, tp⟩
  · simp [Spec.step]
  · simp only [Spec.step]
    cases hrow : Spec.lookupRow M.table q with
    | none => simp
    | some row =>
      rcases row with ⟨tr0, tr1⟩
      dsimp only
      exact filter_update_length_le L hnd tp hd _

theorem filter_run_tape_le (M : Spec.Machine) {L : List Int} (hnd : L.Nodup) :
    (t : Nat) → (L.filter (Spec.run M t).tape).length ≤ t
  | 0 => by
    change (L.filter (fun _ => false)).length ≤ 0
    rw [filter_blank_nil]
    simp
  | t + 1 => by
    simp only [Spec.run]
    have ih := filter_run_tape_le M hnd t
    have hstep := filter_step_tape_le M hnd (Spec.run M t)
    omega

def intRange (start : Int) : Nat → List Int
  | 0     => []
  | k + 1 => start :: intRange (start + 1) k

theorem mem_intRange {start p : Int} : {k : Nat} →
    p ∈ intRange start k → start ≤ p ∧ p < start + ↑k
  | 0, h => nomatch h
  | k + 1, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have ⟨h1, h2⟩ := mem_intRange hmem
      omega

theorem intRange_nodup : (start : Int) → (k : Nat) → (intRange start k).Nodup
  | _, 0 => List.Pairwise.nil
  | start, k + 1 => by
    rw [intRange, List.nodup_cons]
    refine ⟨?_, intRange_nodup (start + 1) k⟩
    intro hmem
    have ⟨h1, _⟩ := mem_intRange hmem
    omega

@[simp] theorem intRange_length (start : Int) : (k : Nat) → (intRange start k).length = k
  | 0     => rfl
  | k + 1 => by simp [intRange, intRange_length (start + 1) k]

theorem getD_replicate_true_append {k : Nat} (rest : List Bool) {i : Nat} (hi : i < k) :
    (List.replicate k true ++ rest).getD i false = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.replicate_succ, List.cons_append, List.getD_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hi)

theorem filter_all_true : {L : List Int} → {f : Int → Bool} →
    (∀ p ∈ L, f p = true) → L.filter f = L
  | [], _, _ => rfl
  | x :: xs, f, h => by
    simp [h x (.head xs), filter_all_true (fun y hy => h y (.tail x hy))]

end Guard
