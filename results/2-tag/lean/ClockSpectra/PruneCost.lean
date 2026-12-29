import ClockSpectra.PruneDelete
import ClockSpectra.Binary

/-! Pruning preserves every physical length. In the presence of an eraser,
a single unavailable letter gives the stronger uniform bound of three. -/

namespace ClockSpectra.Prune
variable {P : Rules} {e : Fin 3} {m : Mask}

theorem binary_reduction (h : ¬ Bounded P [e]) :
    HasClass P (Binary.binary (delete P e)) :=
  lift_class h (Binary.binary_correct _)

theorem erase_binary_cost {Q : Table (Fin 2)} {E : Fin 2} (he : Q E = [])
    (hm : spectrum Q m) : ∃ k, k ≤ 3 ∧ ProgramLength Q m k := by
  let A : Fin 2 := if E = 0 then 1 else 0
  have ne : A ≠ E := by unfold A; split <;> omega
  have c : ∀ i, i = A ∨ i = E := by intro i; omega
  have hc := (Binary.erasing_correct ne c he m).mp hm
  obtain ⟨h₃,h₄⟩ := Binary.erasing_witness ne c he
  have hz : Binary.erasing Q A = .II ∨ Binary.erasing Q A = .III ∨
      Binary.erasing Q A = .IV := by
    unfold Binary.erasing
    split
    · split
      · exact .inr (.inl rfl)
      · split
        · split <;> decide
        · exact .inl rfl
    · exact .inl rfl
  have ht : ∃ j, j ≤ 1 ∧ TokenLength Q (shift m) j := by
    suffices shift m = zero ∨ Realizes Q (Q A) (shift m) by
      rcases this with hz|hp
      · rw [hz]; exact ⟨0,by decide,identity_length_zero Q⟩
      · exact ⟨1,by decide,[A],rfl,by simpa using hp⟩
    rcases hz with hz|hz|hz <;> rw [hz] at hc
    · exact Or.inl (funext hc)
    · cases he' : m 1
      · left
        funext i
        cases i with
        | zero => exact he'
        | succ n => exact hc n
      · right
        have eq : shift m = pulse := by
          funext i
          cases i with
          | zero => exact he'
          | succ n => exact hc n
        rw [eq]
        exact h₃ hz
    · have eq : shift m = fun _ => m 1 := by
        funext i
        change m (i+1) = _
        induction i with
        | zero => rfl
        | succ i ih => exact (hc i).trans ih
      rw [eq]
      cases m 1
      · exact Or.inl rfl
      · exact Or.inr (h₄ hz)
  obtain ⟨j,hj,hw⟩ := ht
  have eq : prepend (m 0) (shift m) = m := by funext i; cases i <;> rfl
  have att := (length_with_eraser he (m 0) (shift m) (2*j+(m 0).toNat)).mpr ⟨j,rfl,hw⟩
  rw [eq] at att
  exact ⟨_,by cases m 0 <;> simp <;> omega,att⟩


theorem delete_cost (h : ¬ Bounded P [e]) {E : Fin 3} (he : P E = [])
    (hm : spectrum P m) : ∃ k, k ≤ 3 ∧ ProgramLength P m k := by
  have hn : E ≠ e := fun h' => h (h' ▸ eraser_bounded he)
  have ho : delete P e (rename e E) = [] := by
    simp [delete,keep_rename e E hn,he]
  rw [delete_spectrum h] at hm
  obtain ⟨k,hk,hw⟩ := erase_binary_cost ho hm
  exact ⟨_,hk,(delete_length h _ _).mpr hw⟩

end ClockSpectra.Prune
