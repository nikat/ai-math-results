import HeapBounds.PhysicalProduct

/-! Comparison tests for a specified rank assignment. The probes are used only to characterize conditional supports. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 320000
set_option maxRecDepth 12000
set_option Elab.async false

variable {α β ι : Type} {n : ℕ}

namespace Flow
def idle : ℕ → Prog
  | 0 => .pure .nil
  | m+1 => .cmp 0 0 (idle m) (.pure .nil)

theorem idle_eval (hn : 0 < n) (σ : Ranks n) (m : ℕ) :
    (idle m).Uses (value σ) (List.range n) ∧ (idle m).cost (value σ) = m := by
  induction m with
  | zero => exact ⟨trivial,rfl⟩
  | succ m ih => simp [idle,Prog.cost,Prog.Uses,ih.1,ih.2,hn,Nat.add_comm]

abbrev Query (n : ℕ) := Fin n × Fin n

def yes (τ : Ranks n) (x : Query n) : Bool := decide (value τ x.1.val ≥ value τ x.2.val)

def matchesList (σ τ : Ranks n) (xs : List (Query n)) := ∀ x ∈ xs, yes σ x = yes τ x

def examine (τ : Ranks n) (m : ℕ) : List (Query n) → Prog
  | [] => idle m
  | x::xs =>
    if yes τ x then .cmp x.1 x.2 (examine τ m xs) (idle xs.length)
    else .cmp x.1 x.2 (idle xs.length) (examine τ m xs)

theorem examine_eval (hn : 0 < n) (σ τ : Ranks n) (m : ℕ) (xs : List (Query n)) :
    (examine τ m xs).Uses (value σ) (List.range n) ∧
    (examine τ m xs).cost (value σ) = xs.length + if matchesList σ τ xs then m else 0 := by
  induction xs with
  | nil =>
    simpa [examine,matchesList] using idle_eval hn σ m
  | cons x xs ih =>
    have p : matchesList σ τ (x::xs) ↔ yes σ x = yes τ x ∧ matchesList σ τ xs := by
      simp [matchesList]
    have d := idle_eval hn σ xs.length
    by_cases z : value σ x.1.val ≥ value σ x.2.val <;> cases a : yes τ x <;>
      simp only [examine,a,p] <;>
      simp [yes,z,Prog.Uses,Prog.cost,ih.1,ih.2,d.1,d.2,Nat.add_assoc,Nat.add_comm,
        Nat.add_left_comm]

def queries (n : ℕ) := (univ : Finset (Query n)).toList

theorem every_match (σ τ : Ranks n) : matchesList σ τ (queries n) ↔ σ = τ := by
  constructor
  · intro h
    let e : Fin n ↪ Fin n := Function.Embedding.refl _
    have a : Inventory.Lower.compress e σ = σ := Inventory.Lower.compress_unique _ _ _
      (fun _ _ => Iff.rfl)
    rw [← a]
    apply Inventory.Lower.compress_unique
    intro i j
    have p := h (j,i) (by simp [queries])
    simp only [yes,value,dite_eq_left i.isLt,dite_eq_left j.isLt,decide_eq_decide] at p
    exact p.symm
  · rintro rfl _ _
    rfl

def witness (τ : Ranks n) (m : ℕ) := examine τ m (queries n)

theorem witness_eval (hn : 0 < n) (σ τ : Ranks n) (m : ℕ) :
    (witness τ m).Uses (value σ) (List.range n) ∧
    (witness τ m).cost (value σ) = (queries n).length + if σ = τ then m else 0 := by
  simpa only [witness,every_match] using examine_eval hn σ τ m (queries n)

theorem witness_paid (hn : 0 < n) {t : Forest} {τ : Ranks n} (h : τ ∈ ranks n t) :
    (acceptAll n).Paid t (witness τ (ranks n t).card) ((queries n).length + 1 : ℝ) := by
  intro _
  refine ⟨fun σ _ => ⟨trivial,(witness_eval hn σ τ _).1⟩,?_⟩
  change (∑ σ ∈ ranks n t, ((witness τ _).cost (value σ) : ℝ)) = _
  simp only [(witness_eval hn _ τ _).2,Nat.cast_add,Nat.cast_ite,Nat.cast_zero,
    sum_add_distrib,sum_const,nsmul_eq_mul]
  simp [h,mul_add,acceptAll]

theorem idle_paid (hn : 0 < n) (t : Forest) :
    (acceptAll n).Paid t (idle ((queries n).length + 1)) ((queries n).length + 1 : ℝ) := by
  intro _
  refine ⟨fun σ _ => ⟨trivial,(idle_eval hn σ _).1⟩,?_⟩
  change (∑ σ ∈ ranks n t, ((idle _).cost (value σ) : ℝ)) = _
  simp [(idle_eval hn _ _).2,acceptAll,mul_add]
end Flow

end
end HeapBounds.Upper

#print axioms HeapBounds.Upper.Flow.witness_paid
