import MSSC.TypeWords
import MSSC.Shuffles

/-! The number of distinct ternary words is a multinomial. We derive
the quotient from an integer identity, with no divisibility assumption.
The same product of factorials counts the labelled shuffles per word. -/
namespace MSSC.Covering

def mult (q : List (Fin 3)) : Nat :=
  fact (q.count 0) * fact (q.count 1) * fact (q.count 2)

def classCount (q : List (Fin 3)) : Nat := fact q.length / mult q

theorem mult_pos (q : List (Fin 3)) : 0 < mult q :=
  Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)

theorem mult_perm {q r : List (Fin 3)} (h : q.Perm r) : mult q = mult r := by
  unfold mult
  rw [h.count_eq, h.count_eq 1, h.count_eq 2]

theorem mult_cons (c : Fin 3) (q : List (Fin 3)) :
    mult (c :: q) = (q.count c + 1) * mult q := by
  have cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases cases with rfl|rfl|rfl <;> simp [mult, fact] <;> ac_rfl

theorem mult_erase {q : List (Fin 3)} {c : Fin 3} (hc : c ∈ q) :
    q.count c * mult (q.erase c) = mult q := by
  have eq := List.perm_cons_erase hc
  rw [mult_perm eq, mult_cons, eq.count_eq c, List.count_cons_self]

theorem count_total (q : List (Fin 3)) :
    q.count 0 + q.count 1 + q.count 2 = q.length := by
  induction q with
  | nil => rfl
  | cons a q ih =>
    have cases : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases cases with rfl|rfl|rfl <;> simp <;> omega

theorem typeWords_mul (q : List (Fin 3)) :
    (typeWords q).length * mult q = fact q.length := by
  by_cases h : q = []
  · subst q; rfl
  have pos := List.length_pos_iff.mpr h
  have step (c : Fin 3) :
      (if c ∈ q then (typeWords (q.erase c)).length else 0) * mult q =
        q.count c * fact (q.length - 1) := by
    by_cases hc : c ∈ q
    · have small := List.length_erase_of_mem hc
      have ih := typeWords_mul (q.erase c)
      rw [small] at ih
      rw [ite_eq_left hc, ← mult_erase hc, ← ih]
      ac_rfl
    · rw [ite_eq_right hc, List.count_eq_zero_of_not_mem hc, Nat.zero_mul, Nat.zero_mul]
  rw [length_typeWords q h, Nat.add_mul, Nat.add_mul, step, step, step,
    ← Nat.add_mul, ← Nat.add_mul, count_total]
  conv => rhs; rw [show q.length = (q.length - 1) + 1 by omega, fact]
  rw [Nat.sub_add_cancel pos]
termination_by q.length
decreasing_by omega

theorem classCount_eq (q : List (Fin 3)) : classCount q = (typeWords q).length :=
  Nat.div_eq_of_eq_mul_left (mult_pos q) (typeWords_mul q).symm

theorem classCount_mul (q : List (Fin 3)) : classCount q * mult q = fact q.length := by
  rw [classCount_eq, typeWords_mul]

theorem classCount_pos (q : List (Fin 3)) : 0 < classCount q := by
  rw [classCount_eq]
  exact List.length_pos_of_mem (mem_typeWords.mpr (List.Perm.refl q))

theorem classCount_step (q : List (Fin 3)) (h : q ≠ []) :
    classCount q =
      (if 0 ∈ q then classCount (q.erase 0) else 0) +
      (if 1 ∈ q then classCount (q.erase 1) else 0) +
      (if 2 ∈ q then classCount (q.erase 2) else 0) := by
  simp only [classCount_eq]
  exact length_typeWords q h

theorem classCount_perm {q r : List (Fin 3)} (h : q.Perm r) :
    classCount q = classCount r := by
  unfold classCount
  rw [h.length_eq, mult_perm h]


private theorem count_cons_map (x : Fin 3) (xs : List (Fin 3)) (ys : List (List (Fin 3))) :
    (ys.map (List.cons x)).count (x::xs) = ys.count xs := by
  rw [List.count_eq_countP, List.countP_map, List.count_eq_countP]
  apply List.countP_congr
  simp

private theorem count_picks (x : Fin 3) (xs : List (Fin 3))
    (ps : List (Fin 3 × List (Fin 3))) (hf : ∀ p ∈ ps, p.1 = x → xs.Perm p.2) :
    (ps.flatMap (fun p => (shuffles p.2).map (List.cons p.1))).count (x :: xs)
      = (ps.map Prod.fst).count x * (shuffles xs).count xs := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons, List.count_append, List.map_cons,
      ih (fun q hq => hf q (List.mem_cons_of_mem _ hq))]
    by_cases h : p.1 = x
    · rw [h, count_cons_map, List.count_cons_self, Nat.succ_mul,
        ← (shuffles_perm (hf p List.mem_cons_self h)).count_eq]
      exact Nat.add_comm _ _
    · have bad : (x :: xs) ∉ (shuffles p.2).map (List.cons p.1) := by
        intro h'
        obtain ⟨_, _, eq⟩ := List.mem_map.mp h'
        exact h (List.cons.inj eq).1
      rw [List.count_eq_zero_of_not_mem bad, List.count_cons_of_ne h, Nat.zero_add]

theorem shuffles_count_self (xs : List (Fin 3)) :
    (shuffles xs).count xs = mult xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [shuffles_step (by simp), count_picks, picks_fst, List.count_cons_self, ih, mult_cons]
    intro p hp he
    have h := picks_perm hp
    rw [he] at h
    exact h.cons_inv

/-- Every distinct type word has the same number of labelled preimages. -/
theorem shuffles_count {xs ys : List (Fin 3)} (h : xs.Perm ys) :
    (shuffles xs).count ys = mult xs := by
  rw [(shuffles_perm h).count_eq, shuffles_count_self, mult_perm h]


private theorem occurs_once {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α}
    (nodup : xs.Nodup) (mem : x ∈ xs) : xs.count x = 1 := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp mem with h|h
    · subst a
      rw [List.count_cons_self, List.count_eq_zero_of_not_mem absent]
    · have ne : a ≠ x := fun e => absent (e ▸ h)
      rw [List.count_cons_of_ne ne]
      exact ih tail h

theorem shuffles_typeWords (q : List (Fin 3)) :
    (shuffles q).Perm (List.replicate (mult q) (typeWords q)).flatten := by
  apply List.perm_iff_count.mpr
  intro x
  rw [List.count_flatten, List.map_replicate, List.sum_replicate_nat]
  by_cases h : x ∈ typeWords q
  · rw [occurs_once (nodup_typeWords q) h, Nat.mul_one,
      shuffles_count (mem_typeWords.mp h).symm]
  · have hx : x ∉ shuffles q :=
      fun hx => h (mem_typeWords.mpr (shuffles_mem.mp hx).symm)
    rw [List.count_eq_zero_of_not_mem h, List.count_eq_zero_of_not_mem hx, Nat.mul_zero]

/-- The labels multiply the size of every subfamily by the same factor. -/
theorem shuffles_filter_length (q : List (Fin 3)) (p : List (Fin 3) → Bool) :
    ((shuffles q).filter p).length = ((typeWords q).filter p).length * mult q := by
  rw [((shuffles_typeWords q).filter p).length_eq, List.filter_flatten,
    List.map_replicate, List.length_flatten, List.map_replicate, List.sum_replicate_nat,
    Nat.mul_comm]

#guard classCount [0, 1, 1, 2, 2, 2] == 60
#guard ((shuffles [0, 1, 1, 2, 2, 2]).filter (fun w => w.head? == some 0)).length == 120

end MSSC.Covering
