import ClockSpectra.Marks
import ClockSpectra.Delay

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

theorem silent (hf : FullProjection P) (hs : ∃ i, shear P (P i) = true)
    (hd : Diagonal P) (q : Quiet P) (i) (hi : shear P (P i) = false) :
    Translates P (P i) zero := by
  have keep (u : List (Fin 3)) (h : ∀ j ∈ u, shear P (P j) = false) (x : Bool) :
      ∀ j ∈ sweep P x u, shear P (P j) = false := by
    induction u generalizing x with
    | nil => simp [sweep]
    | cons j u ih =>
      rw [List.forall_mem_cons] at h
      cases x
      · exact List.forall_mem_append.mpr ⟨diagonal_no_marks hf hs hd h.1,ih h.2 true⟩
      · exact ih h.2 false
  have root (u : List (Fin 3)) (h : ∀ j ∈ u, shear P (P j) = false) (x : Bool) :
      parity (sweep P x u) = false := by
    rw [sweep_stripe]
    apply quiet_product q
    induction u generalizing x with
    | nil => simp [stripe]
    | cons j u ih =>
      rw [List.forall_mem_cons] at h
      cases x
      · exact List.forall_mem_cons.mpr ⟨h.1, ih h.2 true⟩
      · exact ih h.2 false
  have aux (xs : List Bool) (u : List (Fin 3)) (h : ∀ j ∈ u, shear P (P j) = false)
      (a : parity u = false) : parity (run P u xs) = false := by
    induction xs generalizing u with
    | nil => exact a
    | cons x xs ih => exact ih _ (keep u h x) (root u h x)
  intro xs
  exact aux xs _ (diagonal_no_marks hf hs hd hi) (q i hi)

theorem strip (hz : ∀ i, shear P (P i) = false → Translates P (P i) zero)
    (u : List (Fin 3)) (p : Mask) (n : Nat) :
    flipAt P (u.flatMap P) p n =
      flipAt P ((u.filter (fun j => shear P (P j))).flatMap P) p n := by
  have act (v : List (Fin 3)) (r : Mask) : action P (v.flatMap P) r =
      action P ((v.filter (fun j => shear P (P j))).flatMap P) r := by
    induction v generalizing r with
    | nil => rfl
    | cons i v ih =>
      rw [List.flatMap_cons,action_append]
      cases e : shear P (P i)
      · have iden : action P (P i) r = r := by
          funext l
          simp only [action,hz i e (history r l),zero,Bool.xor_false]
        simpa only [List.filter_cons,e,Bool.false_eq_true,ite_false,iden] using ih r
      · simp only [List.filter_cons,e,ite_true,List.flatMap_cons,action_append,ih]
  exact Bool.xor_right_inj.mp (congrFun (act u p) n)

theorem flip_zero (u : List (Fin 3)) (p : Mask) : flipAt P u p 0 = parity u := rfl

theorem flip_succ (u : List (Fin 3)) (p : Mask) (n : Nat) :
    flipAt P u p (n+1) = flipAt P (sweep P (p 0) u) (shift p) n := by
  simp only [flipAt,run_history]

theorem state_linear (hf : FullProjection P) (hs : ∃ i, shear P (P i) = true)
    (hd : Diagonal P) (q : Quiet P) (η θ : Bool)
    (rule : ∀ i, shear P (P i) = true → second P (P i) = ((η && parity (P i)) ^^ θ))
    (i) (hi : shear P (P i) = true) : Linear P (P i) (!η) 1 := by
  apply Linear.of_flip_update η (fun _ => θ)
  intro p n
  induction n generalizing i p with
  | zero =>
    rw [flip_succ,flip_zero,flip_zero,Bool.xor_assoc,← rule i hi]
    unfold shear at hi
    cases p 0
    · simp [second]
    · exact (by decide : ∀ a b : Bool, (a ^^ b) = true → b = (true ^^ a)) _ _ hi
  | succ n ih =>
    let u := stripe (p 0) (P i)
    obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp (diagonal_one_mark hf hs hd hi (p 0))
    have hm : j ∈ u.filter (fun j => shear P (P j)) := by unfold u; rw [hj]; simp
    have eq (l) : flipAt P (P i) p (l+1) = flipAt P (P j) (shift p) l := by
      rw [flip_succ,sweep_stripe,strip (silent hf hs hd q),hj]
      simp
    rw [eq,eq]
    exact ih j (List.mem_filter.mp hm).2 (shift p)


theorem exclude (hf : FullProjection P) (hd : Diagonal P) (A B C : Fin 3)
    (cover : ∀ i, i = A ∨ i = B ∨ i = C)
    (ha : shear P (P A) = true) (hb : shear P (P B) = true) (hc : shear P (P C) = false)
    (ra : parity (P A) = false) (rb : parity (P B) = true) (rc : parity (P C) = false) :
    False := by
  have hs : ∃ i, shear P (P i) = true := ⟨_,ha⟩
  have q : Quiet P := by
    intro i hi
    rcases cover i with rfl|rfl|rfl
    · exact ra
    · simp [hb] at hi
    · exact rc
  let η := second P (P B) ^^ second P (P A)
  let θ := second P (P A)
  have rule (i) (hi : shear P (P i) = true) :
      second P (P i) = ((η && parity (P i)) ^^ θ) := by
    rcases cover i with rfl|rfl|rfl
    · simp [θ,ra]
    · simp [η,θ,rb]
    · simp [hc] at hi
  have lin (i) : Linear P (P i) (!η) (markWeight P i) := by
    unfold markWeight
    cases h : shear P (P i)
    · exact Linear.of_translates (silent hf hs hd q i h) _
    · exact state_linear hf hs hd q η θ rule i h
  obtain ⟨m,⟨w,hw⟩,h₁,_⟩ := hf true false
  have hh := (realizes_step hw false).2
  rw [sweep_stripe] at hh
  have z := Linear.tokens_zero lin hh
  have eq := quiet_product q (stripe false w) (fun i hi => by
    simpa [markWeight] using z i hi)
  rw [← sweep_stripe] at eq
  exact Bool.false_ne_true (eq.symm.trans ((hw.2 [false]).trans h₁))

end TwoMarks
end ClockSpectra
