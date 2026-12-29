import ClockSpectra.Marks

/-!
# The two lower rows in the one-mark case

Once the second flip of the even lower row vanishes, both lower tokens
obey the same scalar recursion. To handle a nonzero second flip, apply
mass rigidity first at weights (0,1,1) and then at weights (0,1,2).
-/

namespace ClockSpectra
variable {P : Table (Fin 3)}

namespace LowerRows
private def supported (B C : Fin 3) (w : List (Fin 3)) := ∀ i ∈ w, i = B ∨ i = C

private theorem stripe_supported {B C : Fin 3} {w : List (Fin 3)}
    (h : supported B C w) (x : Bool) : supported B C (stripe x w) := by
  unfold supported at *
  induction w generalizing x with
  | nil => simp [stripe]
  | cons i w ih =>
    rw [List.forall_mem_cons] at h
    cases x
    · exact List.forall_mem_cons.mpr ⟨h.1,ih h.2 true⟩
    · exact ih h.2 false

private theorem product_supported {B C : Fin 3} {w : List (Fin 3)}
    (hB : supported B C (P B)) (hC : supported B C (P C)) (h : supported B C w) :
    supported B C (w.flatMap P) := by
  intro j hj
  obtain ⟨i,hi,hj⟩ := List.mem_flatMap.mp hj
  rcases h i hi with rfl | rfl
  · exact hB _ hj
  · exact hC _ hj

private theorem equal_sections {u : List (Fin 3)} (h : shear P u = false)
    (x : Bool) : parity (sweep P x u) = second P u := by
  cases x
  · rfl
  · exact (by decide : ∀ a b : Bool, (a ^^ b) = false → b = a) _ _ h

private theorem step {B C : Fin 3} {ν : Bool}
    (h : ∀ i, i = B ∨ i = C → ∀ x, parity (sweep P x (P i)) = (parity (P i) && ν))
    {w : List (Fin 3)} (hw : supported B C w) (x : Bool) :
    parity (sweep P x (w.flatMap P)) = (parity (w.flatMap P) && ν) := by
  unfold supported at hw
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.forall_mem_cons] at hw
    rw [List.flatMap_cons, sweep_append, parity_append, parity_append, h i hw.1, ih hw.2,
      Bool.and_xor_distrib_right]

private theorem iterated {B C : Fin 3} {ν : Bool}
    (hB : supported B C (P B)) (hC : supported B C (P C))
    (h : ∀ i, i = B ∨ i = C → ∀ x, parity (sweep P x (P i)) = (parity (P i) && ν))
    {w : List (Fin 3)} (hw : supported B C w) (xs : List Bool) :
    parity (run P (w.flatMap P) xs) = (parity (w.flatMap P) && if xs.length = 0 then true else ν) := by
  induction xs generalizing w with
  | nil => simp [run]
  | cons x xs ih =>
    have hw' := stripe_supported (product_supported hB hC hw) x
    have g := ih hw'
    rw [← sweep_stripe,step h hw] at g
    rw [run,g]
    cases ν <;> simp

private theorem translate {B C : Fin 3}
    (hB : supported B C (P B)) (hC : supported B C (P C))
    (hb : shear P (P B) = false) (hc : shear P (P C) = false)
    (rb : parity (P B) = true) (rc : parity (P C) = false)
    (hsec : second P (P C) = false) :
    Translates P (P C) zero ∧ ∃ ν : Bool, Translates P (P B) (fun n => if n = 0 then true else ν) := by
  let ν := second P (P B)
  have h : ∀ i, i = B ∨ i = C → ∀ x, parity (sweep P x (P i)) = (parity (P i) && ν) := by
    intro i hi x
    rcases hi with rfl | rfl
    · rw [equal_sections hb,rb]; rfl
    · rw [equal_sections hc,rc,hsec]; rfl
  constructor
  · intro xs
    simpa [zero,rc] using iterated hB hC h (w := [C]) (by simp [supported]) xs
  · refine ⟨ν,fun xs => ?_⟩
    simpa [rb] using iterated hB hC h (w := [B]) (by simp [supported]) xs

private theorem supported_length {B C : Fin 3} {q : Fin 3 → Nat}
    (hB : q B = 1) (hC : q C = 1) {w : List (Fin 3)} (h : supported B C w) :
    mass q w = w.length := by
  unfold supported at h
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.forall_mem_cons] at h
    have hi : q i = 1 := by rcases h.1 with rfl | rfl <;> assumption
    rw [mass_cons,hi,ih h.2,List.length_cons,Nat.add_comm]

private theorem length_two {α : Type} {w : List α} (h : w.length = 2) :
    ∃ x y, w = [x,y] := by
  cases w with
  | nil => contradiction
  | cons x w =>
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (show w.length = 1 by simp at h; exact h)
    exact ⟨x,y,rfl⟩

private theorem exception (A B C : Fin 3)
    (cover : ∀ i, i = A ∨ i = B ∨ i = C)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hB : supported B C (P B)) (hC : supported B C (P C))
    (hb : shear P (P B) = false) (hc : shear P (P C) = false)
    (rb : parity (P B) = true) (rc : parity (P C) = false)
    (rigid : ∀ q : Fin 3 → Nat, (∀ i, 2 * q i ≤ mass q (P i)) →
      ∀ i, mass q (P i) = 2 * q i)
    (hsec : second P (P C) = true) : P B = [C] ∧ P C = [B,B] := by
  have sec (x : Bool) : parity (sweep P x (P C)) = true := (equal_sections hc x).trans hsec
  have even : (P C).length % 2 = 0 := by simp [parity] at rc; omega
  have odd : (P B).length % 2 = 1 := by simpa [parity] using rb
  have lo : 2 ≤ (P C).length := by
    have hn : (P C).length ≠ 0 := by
      intro h
      rw [List.length_eq_zero_iff.mp h] at hsec
      exact Bool.false_ne_true hsec
    omega
  let q : Fin 3 → Nat := fun i => if i = A then 0 else 1
  have qa : q A = 0 := by simp [q]
  have qb : q B = 1 := by simp [q,Ne.symm hAB]
  have qc : q C = 1 := by simp [q,Ne.symm hAC]
  have mb := supported_length qb qc hB
  have mc := supported_length qb qc hC
  have lb : (P B).length = 1 := by
    apply Classical.byContradiction
    intro hn
    have bound : ∀ i, 2 * q i ≤ mass q (P i) := by
      intro i
      rcases cover i with rfl | rfl | rfl <;> omega
    have ht := rigid q bound B
    omega
  have ruleB : P B = [C] := by
    obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp lb
    have h := hB i (by simp [hi])
    rw [hi] at hb
    have hz : parity (P i) = false := by simpa [shear,sweep] using hb
    rcases h with rfl | rfl
    · simp [rb] at hz
    · exact hi
  let r : Fin 3 → Nat := fun i => if i = C then 2 else q i
  have ra : r A = 0 := by simp [r,hAC,qa]
  have rb' : r B = 1 := by simp [r,hBC,qb]
  have rc' : r C = 2 := by simp [r]
  have upper : mass r (P C) ≤ 4 := by
    apply Classical.byContradiction
    intro hn
    have mb' : mass r (P B) = 2 := by simp [ruleB,rc']
    have bound : ∀ i, 2 * r i ≤ mass r (P i) := by
      intro i
      rcases cover i with rfl | rfl | rfl <;> omega
    have ht := rigid r bound C
    omega
  have qr : ∀ i, q i ≤ r i := by
    intro i
    rcases cover i with rfl | rfl | rfl <;> omega
  have lc : (P C).length = 2 := by
    have le := mass_le qr (P C)
    apply Classical.byContradiction
    intro hn
    have same : mass q (P C) = mass r (P C) := by omega
    have onlyB (j) (hj : j ∈ P C) : j = B := by
      have ht := mass_eq_on_letters qr same j hj
      rcases hC j hj with rfl | rfl
      · rfl
      · omega
    have four : P C = [B,B,B,B] :=
      (List.eq_replicate_iff (n := 4) (a := B) (l := P C)).mpr ⟨by omega,onlyB⟩
    rw [four] at hsec
    simp [second,sweep,parity_append] at hsec
  obtain ⟨i,j,he⟩ := length_two lc
  have oddB (k) (hk : k ∈ P C) (h : parity (P k) = true) : k = B := by
    rcases hC k hk with rfl | rfl
    · rfl
    · simp [rc] at h
  have hi := oddB i (by simp [he]) (by simpa [he,sweep] using sec false)
  have hj := oddB j (by simp [he]) (by simpa [he,sweep] using sec true)
  exact ⟨ruleB,by rw [he,hi,hj]⟩

end LowerRows

/-- The lower actions are translations, except for the unique pair whose
    fourth-bit obstruction is handled separately. -/
theorem lower_dichotomy {P : Table (Fin 3)} (hf : FullProjection P) (hd : Diagonal P)
    (A B C : Fin 3) (cover : ∀ i, i = A ∨ i = B ∨ i = C)
    (ha : shear P (P A) = true) (hb : shear P (P B) = false)
    (hc : shear P (P C) = false) (rb : parity (P B) = true) (rc : parity (P C) = false) :
    (P B = [C] ∧ P C = [B,B]) ∨
      (Translates P (P C) zero ∧ ∃ ν : Bool, Translates P (P B) (fun n => if n = 0 then true else ν)) := by
  have hAB : A ≠ B := by rintro rfl; simp [ha] at hb
  have hAC : A ≠ C := by rintro rfl; simp [ha] at hc
  have hBC : B ≠ C := by rintro rfl; simp [rb] at rc
  have sub (i) (hi : shear P (P i) = false) : LowerRows.supported B C (P i) := by
    intro j hj
    have h := diagonal_no_marks hf ⟨A,ha⟩ hd hi j hj
    rcases cover j with he | he
    · simp [he,ha] at h
    · exact he
  cases hx : second P (P C)
  · exact Or.inr (LowerRows.translate (sub B hb) (sub C hc) hb hc rb rc hx)
  · have hbounded : Bounded P (P A) := by
      simpa [run,sweep] using bounded_run (full_bounded hf A) [false]
    exact Or.inl (LowerRows.exception A B C cover hAB hAC hBC (sub B hb) (sub C hc)
      hb hc rb rc (fun q hq => mass_rigidity hbounded (hd.reaches_all ha) q (Or.inl hq)) hx)

end ClockSpectra

