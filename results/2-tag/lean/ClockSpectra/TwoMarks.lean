import ClockSpectra.Sandwich

/-! The affine two-state update in the diagonal case with two marks. -/
namespace ClockSpectra
namespace TwoMarks
variable {P : Table (Fin 3)}

def Quiet (P : Table (Fin 3)) : Prop :=
  ∀ i, shear P (P i) = false → parity (P i) = false

theorem quiet_product (q : Quiet P) (u : List (Fin 3))
    (h : ∀ i ∈ u, shear P (P i) = false) : parity (u.flatMap P) = false := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatMap_cons,parity_append,q i h.1, ih h.2]; rfl

theorem exclude (hf : FullProjection P) (hd : Diagonal P) (A B C : Fin 3)
    (cover : ∀ i, i = A ∨ i = B ∨ i = C)
    (ha : shear P (P A) = true) (hb : shear P (P B) = true) (hc : shear P (P C) = false)
    (ra : parity (P A) = false) (rb : parity (P B) = true) (rc : parity (P C) = false) :
    False := by
  have hs : ∃ i, shear P (P i) = true := ⟨_,ha⟩
  have q : Quiet P := by
    intro i hi
    rcases cover i with rfl|rfl|rfl
    · simp [ha] at hi
    · simp [hb] at hi
    · exact rc
  have lo : LowerRows.Scalar P false := by
    intro i hi
    change parity (sweep P false (P i)) = false
    rw [sweep_stripe]
    exact quiet_product q _ fun j hj =>
      diagonal_no_marks hf hs hd hi j (stripe_subset _ hj)
  let η := second P (P B) ^^ second P (P A)
  let θ := second P (P A)
  have base (i) : Marked.offset P η (P i) = (θ && shear P (P i)) := by
    rcases cover i with e|e|e <;> subst i
    · simp [Marked.offset,θ,ra,ha]
    · simp [Marked.offset,θ,η,rb,hb]
    · simp [Marked.offset,rc,hc,lo C hc]
  have all (u : List (Fin 3)) (hu : mass (markWeight P) u ≤ 1) :
      Marked.offset P η (u.flatMap P) = (θ && shear P (u.flatMap P)) := by
    induction u with
    | nil => simp [Marked.offset,second,shear,sweep]
    | cons i u ih =>
      rw [mass_cons] at hu
      rw [List.flatMap_cons,Marked.offset_mul,base,ih (by omega),shear_append,
        Bool.and_xor_distrib_left]
      cases hi : shear P (P i)
      · simp [q i hi]
      · have hz : mass (markWeight P) u = 0 := by simp [markWeight,hi] at hu; omega
        simp [(lo.product hz).1]
  apply Marked.exclude hf hs hd lo (η := η) (θ := θ)
  intro i hi x
  have h := all (stripe x (P i)) (by rw [diagonal_mark_stripe hf hs hd,markWeight,hi]; decide)
  simpa [← sweep_stripe, hd.at_production, hi] using h

end TwoMarks
end ClockSpectra
