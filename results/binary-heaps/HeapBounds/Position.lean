import HeapBounds.Slots

/-! # Mean position of a selected rank

The six selected ranks cut the seven unused ranks into seven gaps.
Cyclically permuting the gaps gives a bijection on the choice of slots.
The resulting recurrence determines all six sums at once.
-/

namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open Finset
noncomputable section

namespace GapRotation

/-- Append a sentinel immediately after the last possible rank. -/
def mark (s : Slots) (j : ℕ) : ℕ :=
  if h : j < 6 then (pos s ⟨j,h⟩).val else 13

theorem mark_fin (s : Slots) (j : Fin 6) : mark s j.val = (pos s j).val := by
  rw [mark,dite_eq_left j.isLt]

theorem mark_end (s : Slots) : mark s 6 = 13 := by simp [mark]

theorem mark_le (s : Slots) (i : ℕ) : mark s i ≤ 13 := by
  rw [mark]
  split
  · exact (Fin.isLt _).le
  · exact le_rfl

theorem mark_lt (s : Slots) {i j : ℕ} (ij : i < j) (hj : j ≤ 6) :
    mark s i < mark s j := by
  have hi := ij.trans_le hj
  rw [mark,mark,dite_eq_left hi]
  split
  · rename_i lt
    exact (s.1.orderEmbOfFin s.2).strictMono (show (⟨i,hi⟩ : Fin 6) < ⟨j,lt⟩ from ij)
  · exact Fin.isLt _

/-- Remove the first gap and the selected rank following it, append a
new selected rank, and place the removed gap at the end. -/
def shifted (s : Slots) (j : Fin 6) : Fin 13 :=
  ⟨mark s (j.val+1) - (mark s 0 + 1), by have := mark_le s (j.val+1); omega⟩

theorem shifted_mono (s : Slots) : StrictMono (shifted s) := by
  intro i j hij
  have h := mark_lt s (i := i.val+1) (j := j.val+1) (Nat.succ_lt_succ hij) j.isLt
  have l := mark_lt s (show 0 < i.val+1 by omega) i.isLt
  rw [Fin.lt_def]
  dsimp only [shifted]
  omega

def rotate (s : Slots) : Slots :=
  ⟨univ.image (shifted s),by
    rw [card_image_of_injective _ (shifted_mono s).injective,card_univ,Fintype.card_fin]⟩

theorem rotate_pos (s : Slots) (j : Fin 6) : pos (rotate s) j = shifted s j := by
  have e : shifted s = (rotate s).1.orderEmbOfFin (rotate s).2 :=
    orderEmbOfFin_unique (rotate s).2 (fun x => mem_image_of_mem _ (mem_univ x))
      (shifted_mono s)
  exact (congrFun e j).symm

theorem rotate_mark (s : Slots) {j : ℕ} (hj : j < 6) :
    mark (rotate s) j + mark s 0 + 1 = mark s (j+1) := by
  have h := mark_lt s (show 0 < j+1 by omega) hj
  rw [show mark (rotate s) j = _ from mark_fin (rotate s) ⟨j,hj⟩,rotate_pos]
  dsimp only [shifted]
  omega

/-- The last shifted rank determines the first gap. The other five
shifted ranks then recover all the remaining selected ranks. -/
theorem rotate_injective : Function.Injective rotate := by
  intro s t he
  have first : mark s 0 = mark t 0 := by
    have a := rotate_mark s (by decide : 5 < 6)
    have b := rotate_mark t (by decide : 5 < 6)
    rw [he,mark_end] at a
    rw [mark_end] at b
    omega
  have all (j : ℕ) (hj : j < 6) : mark s j = mark t j := by
    cases j with
    | zero => exact first
    | succ j =>
      rw [← rotate_mark s (by omega : j < 6),← rotate_mark t (by omega : j < 6),
        he,first]
  have f : pos s = pos t := by
    funext j
    exact Fin.ext ((mark_fin s j).symm.trans ((all j j.isLt).trans (mark_fin t j)))
  have e := congrArg (fun g : Fin 6 → Fin 13 => univ.image g) f
  apply Subtype.ext
  change univ.image (s.1.orderEmbOfFin s.2) = univ.image (t.1.orderEmbOfFin t.2) at e
  rwa [image_orderEmbOfFin_univ,image_orderEmbOfFin_univ] at e

def total (j : ℕ) : ℕ := ∑ s : Slots, mark s j

theorem recurrence {j : ℕ} (hj : j < 6) :
    total (j+1) = total j + total 0 + 1716 := by
  let e : Slots ≃ Slots := Equiv.ofBijective rotate
    (Finite.injective_iff_bijective.mp rotate_injective)
  have changeVar : (∑ s : Slots, mark (rotate s) j) = total j :=
    Equiv.sum_comp e (fun s => mark s j)
  have eq := sum_congr (s₁ := (univ : Finset Slots)) rfl
    (fun s _ => (rotate_mark s hj).symm)
  rw [sum_add_distrib,sum_add_distrib,changeVar,sum_const,card_univ,slots_card] at eq
  rw [smul_eq_mul,mul_one] at eq
  exact eq

private theorem linear (T : ℕ → ℕ)
    (step : ∀ {j : ℕ}, j < 6 → T (j+1) = T j + T 0 + 1716)
    (j : ℕ) (hj : j ≤ 6) :
    T j = T 0 + j * (T 0 + 1716) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [step hj,ih (by omega)]
    ring

theorem total_eq (j : ℕ) (hj : j ≤ 6) :
    total j = total 0 + j * (total 0 + 1716) :=
  linear total recurrence j hj

theorem total_zero : total 0 = 1716 := by
  have e := total_eq 6 le_rfl
  have sentinel : total 6 = 1716 * 13 := by
    simp only [total,mark_end,sum_const,card_univ,slots_card,smul_eq_mul]
  rw [sentinel] at e
  omega

end GapRotation

open GapRotation in
theorem sum_pos (j : Fin 6) :
    (∑ s : Slots, (pos s j).val) = 1716 * (2*j.val + 1) := by
  simp_rw [← mark_fin]
  rw [← total,total_eq _ j.isLt.le,total_zero]
  ring

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation

#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.sum_pos
