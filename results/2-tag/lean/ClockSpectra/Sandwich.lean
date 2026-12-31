import ClockSpectra.Delay
import ClockSpectra.Lower

/-!
# A common affine update for persistent shear

On a product with at most one mark, the defect of the second flip
propagates by the lower multiplier. One offset therefore suffices for
both the one- and two-mark cases. No positions of marks need tracking.
-/
namespace ClockSpectra
namespace Marked
open LowerRows
variable {P : Table (Fin 3)} {ν η θ : Bool}

def offset (P : Table (Fin 3)) (η : Bool) (w : List (Fin 3)) :=
  second P w ^^ (η && parity w)

theorem offset_mul (P : Table (Fin 3)) (η : Bool) (u v : List (Fin 3)) :
    offset P η (u ++ v) = (offset P η u ^^ offset P η v ^^ (parity u && shear P v)) := by
  simp only [offset,Primitive.second_mul,parity_append,Bool.and_xor_distrib_left]
  simp [Bool.xor_comm,Bool.xor_left_comm]

def Law (P : Table (Fin 3)) (ν η θ : Bool) :=
  ∀ i, shear P (P i) = true → ∀ x,
    offset P η (sweep P x (P i)) = ((ν && offset P η (P i)) ^^ θ)

variable (hf : FullProjection P) (hs : ∃ i, shear P (P i) = true) (hd : Diagonal P)
  (lo : Scalar P ν) (law : Law P ν η θ)

private theorem stable (hd : Diagonal P) (u : List (Fin 3)) (x : Bool) :
    shear P (sweep P x (u.flatMap P)) = shear P (u.flatMap P) := by
  rw [← sweep_double P false u,hd]

include hf hs hd lo law in
private theorem propagate {u : List (Fin 3)} (hu : mass (markWeight P) u ≤ 1) (x : Bool) :
    offset P η (sweep P x (u.flatMap P)) =
      ((ν && offset P η (u.flatMap P)) ^^ (θ && shear P (u.flatMap P))) := by
  induction u generalizing x with
  | nil => simp [offset,sweep,second,shear]
  | cons i u ih =>
    rw [mass_cons] at hu
    have low (h : shear P (P i) = false) :
        parity (sweep P x (P i)) = (ν && parity (P i)) := by
      simpa using lo.step (u := [i]) (by simp [markWeight,h]) x
    have head : offset P η (sweep P x (P i)) =
        ((ν && offset P η (P i)) ^^ (θ && shear P (P i))) := by
      cases hi : shear P (P i)
      · have h := (lo.product (u := stripe x (P i))
          (by rw [diagonal_mark_stripe hf hs hd]; simp [markWeight,hi])).2
        rw [← sweep_stripe] at h
        simp [offset,h,lo i hi,low hi,Bool.and_xor_distrib_left,Bool.and_left_comm]
      · simpa using law i hi x
    have cross : (parity (sweep P x (P i)) && shear P (u.flatMap P)) =
        (ν && (parity (P i) && shear P (u.flatMap P))) := by
      cases hi : shear P (P i)
      · rw [low hi,Bool.and_assoc]
      · have hz : mass (markWeight P) u = 0 := by simp [markWeight,hi] at hu; omega
        simp [(lo.product hz).1]
    rw [List.flatMap_cons,sweep_append,offset_mul,head,ih (by omega),stable hd,cross,
      offset_mul,shear_append]
    simp [Bool.and_xor_distrib_left,Bool.xor_comm,Bool.xor_left_comm]

private def advance (ν θ : Bool) : Nat → Bool → Bool
  | 0, a => a
  | n+1, a => advance ν θ n ((ν && a) ^^ θ)

include hf hs hd lo law in
private theorem evolution (p : Mask) (n : Nat) {u : List (Fin 3)}
    (hu : mass (markWeight P) u ≤ 1) (hb : shear P (u.flatMap P) = true) :
    flipAt P (u.flatMap P) p (n+1) =
      (p n ^^ (η && flipAt P (u.flatMap P) p n) ^^
        advance ν θ n (offset P η (u.flatMap P))) := by
  induction n generalizing u p with
  | zero =>
    change parity (sweep P (p 0) (u.flatMap P)) =
      (p 0 ^^ (η && parity (u.flatMap P)) ^^ offset P η (u.flatMap P))
    unfold offset second
    cases p 0
    · exact (by decide : ∀ a b : Bool, a = (false ^^ b ^^ (a ^^ b))) _ _
    · exact (by decide : ∀ a b c : Bool, (a ^^ b) = true →
        b = (true ^^ c ^^ (a ^^ c))) _ _ _ hb
  | succ n ih =>
    have h := ih (shift p) (u := stripe (p 0) (u.flatMap P))
      (by rw [Fourth.mark_count hf hs hd]; exact hu)
      (by rw [← sweep_stripe,stable hd,hb])
    rw [← sweep_stripe,propagate hf hs hd lo law hu,hb,Bool.and_true] at h
    simpa only [flipAt,run_history,shift,advance] using h

include hf hs hd lo law in
theorem exclude : False := by
  have each (i) : Linear P (P i) (!η) (markWeight P i) := by
    cases hi : shear P (P i)
    · have h := lo.translate hf hs hd (u := [i]) (by simp [markWeight,hi])
      simpa [markWeight,hi] using Linear.of_translates h (!η)
    · rw [markWeight,hi]
      apply Linear.of_flip_update η (fun n => advance ν θ n (offset P η (P i)))
      intro p n
      simpa using evolution hf hs hd lo law p n (u := [i])
        (by simp [markWeight,hi]) (by simpa using hi)
  obtain ⟨m,⟨w,hw⟩,h₁,h₂⟩ := hf false true
  have ht := (realizes_step hw false).2
  rw [sweep_stripe] at ht
  have zero := (Linear.flatMap P (markWeight P) each _).eq_zero_of_translates ht
  have eq := (lo.product zero).2
  rw [← sweep_stripe,show second P (sweep P false w) = m 2 from hw.2 [false,false],
    show parity (sweep P false w) = m 1 from hw.2 [false],h₁,h₂,Bool.and_false] at eq
  contradiction

end Marked

/-- One marked source over the identity and a lower translation by
a pulse or a constant cannot have full two-bit projection. -/
theorem one_mark_delay {P : Table (Fin 3)} (hf : FullProjection P) (hd : Diagonal P)
    (A B C : Fin 3) (cover : ∀ i, i = A ∨ i = B ∨ i = C)
    (ha : shear P (P A) = true) (hb : shear P (P B) = false)
    (hc : shear P (P C) = false) (hz : Translates P (P C) zero)
    (ν : Bool) (ht : Translates P (P B) (fun n => if n = 0 then true else ν)) : False := by
  let η := transfer P (second P) (P A)
  let θ := Marked.offset P η (sweep P false (P A)) ^^ (ν && Marked.offset P η (P A))
  apply Marked.exclude hf ⟨A,ha⟩ hd (ν := ν) (η := η) (θ := θ)
  · intro i hi
    rcases cover i with e|e|e <;> subst i
    · simp [ha] at hi
    · rw [show second P (P B) = ν from ht [false], show parity (P B) = true from ht []]
      simp
    · rw [show second P (P C) = false from hz [false], show parity (P C) = false from hz []]
      simp
  · intro i hi x
    have eq : i = A := by rcases cover i with h|rfl|rfl <;> simp_all
    subst i
    unfold θ
    simp only [Bool.xor_left_comm (ν && _), Bool.xor_self, Bool.xor_false]
    cases x
    · rfl
    · unfold Marked.offset η transfer
      exact (by decide : ∀ a b c d : Bool, (a ^^ b) = true →
        (d ^^ ((c ^^ d) && b)) = (c ^^ ((c ^^ d) && a))) _ _ _ _ ha

end ClockSpectra
