import DualColoring.Circuit
import DualColoring.Graph

/-!
# From the circuit to an explicit list of partitions

This enumerator is a specification only. The evaluator in Circuit does not
construct this list. The maximum vertex is first in every emitted block.
-/

namespace DualColoring.Circuit
open Lean.Grind Lean.Grind.Semiring

universe u
variable {R : Type u} [CommSemiring R] (C : Choices)

def opts (v : Nat) : List (List Nat) := [] :: C.atRoot v

def parts : Nat → Live → List (List (List Nat))
  | 0, _ => [[]]
  | n+1, s =>
    if s n then
      (opts C n).flatMap fun q =>
        if q.all s then (parts n (erase s q)).map ((n :: q) :: ·) else []
    else parts n s

def value (L : Nat → R) (y : Nat → Nat → R) : List (List Nat) → R
  | [] => 1
  | [] :: _ => 0
  | (n :: q) :: p => weight L y n q * value L y p

theorem total_append {α : Type} (f : α → R) (a b : List α) :
    total (a ++ b) f = total a f + total b f := by
  induction a with
  | nil => rw [List.nil_append, total, add_comm, add_zero]
  | cons i a ih => simp only [List.cons_append, total, ih, add_assoc]

theorem total_flatMap {α β : Type} (l : List α) (g : α → List β) (f : β → R) :
    total (l.flatMap g) f = total l (fun a => total (g a) f) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons, total_append, ih, total]

theorem total_map {α β : Type} (l : List α) (g : α → β) (f : β → R) :
    total (l.map g) f = total l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, total, ih, total]

variable (L : Nat → R) (y : Nat → Nat → R)

theorem Z_eq_sum (n : Nat) (s : Live) :
    Z C L y n s = total (parts C n s) (value L y) := by
  induction n generalizing s with
  | zero => simp [Z, parts, total, value, add_zero]
  | succ n ih =>
    rw [Z, parts]
    split
    · rw [total_flatMap, opts, total, List.all_nil, if_pos rfl, erase, total_map]
      simp only [value, weight, prod, one_mul]
      rw [ih s]
      congr 1
      apply total_congr
      intro q _
      split
      · rw [total_map, ih, mul_total]
        rfl
      · rfl
    · exact ih _

theorem circuit_eq_sum (ct : ∀ a : R, a + a = 0) (sq : ∀ i, L i * L i = 0)
    (n : Nat) :
    activeProd (root C L y) (fun _ => true) n =
      total (parts C n (fun _ => true)) (value L y) :=
  (free_root_identity C L y ct sq n).trans (Z_eq_sum C L y n _)


def liveList : Nat → Live → List Nat
  | 0, _ => []
  | n+1, s => if s n then n :: liveList n s else liveList n s

theorem mem_live {i n : Nat} {s : Live} :
    i ∈ liveList n s ↔ i < n ∧ s i = true := by
  induction n with
  | zero => simp [liveList]
  | succ n ih =>
    rw [liveList]
    split
    · rw [List.mem_cons, ih]; grind
    · rw [ih]; grind

theorem nd_live (n : Nat) (s : Live) : (liveList n s).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih => rw [liveList]; split <;> simp [mem_live, ih]

theorem live_split {n : Nat} {s : Live} {q : List Nat} (nd : q.Nodup)
    (lt : ∀ i ∈ q, i < n) (hs : q.all s = true) :
    (q ++ liveList n (erase s q)).Perm (liveList n s) := by
  apply List.perm_iff_count.mpr
  intro i
  rw [List.count_append, nd.count, (nd_live _ _).count, (nd_live _ _).count]
  by_cases hi : i ∈ q
  · simp [hi, mem_live, erase_apply, lt i hi, List.all_eq_true.mp hs i hi]
  · simp [hi, mem_live, erase_apply]

theorem opts_spec {v : Nat} {q : List Nat} (h : q ∈ opts C v) :
    q.Nodup ∧ ∀ i ∈ q, i < v := by
  rcases List.mem_cons.mp h with rfl | hm
  · simp
  · exact ⟨C.distinct v q hm, C.earlier v q hm⟩

end DualColoring.Circuit
