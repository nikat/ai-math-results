import ClockSpectra.Marks
import ClockSpectra.Fourth

/-!
# The two lower rows in the one-mark case

Once the second flip of the even lower row vanishes, both lower tokens
obey the same scalar recursion. The lift modulo four forces this
vanishing directly, regardless of the lengths of the lower rules.
-/

namespace ClockSpectra
variable {P : Table (Fin 3)}

namespace LowerRows
/-- Unmarked generators have a common multiplier on their first flip. -/
def Scalar (P : Table (Fin 3)) (ν : Bool) :=
  ∀ i, shear P (P i) = false → second P (P i) = (ν && parity (P i))

variable {ν : Bool} {u : List (Fin 3)}

theorem Scalar.product (lo : Scalar P ν) (h : mass (markWeight P) u = 0) :
    shear P (u.flatMap P) = false ∧
    second P (u.flatMap P) = (ν && parity (u.flatMap P)) := by
  induction u with
  | nil => simp [shear,second,sweep]
  | cons i u ih =>
    rw [mass_cons,Nat.add_eq_zero_iff] at h
    have hi : shear P (P i) = false := by simpa [markWeight] using h.1
    obtain ⟨h₀,h₁⟩ := ih h.2
    simp [shear_append,Primitive.second_mul,hi,h₀,lo i hi,h₁,parity_append,
      Bool.and_xor_distrib_left]

theorem Scalar.step (lo : Scalar P ν) (h : mass (markWeight P) u = 0) (x : Bool) :
    parity (sweep P x (u.flatMap P)) = (ν && parity (u.flatMap P)) := by
  obtain ⟨hs,hc⟩ := lo.product h
  rw [← hc]
  cases x
  · rfl
  · exact (by decide : ∀ a b : Bool, (a ^^ b) = false → b = a) _ _ hs

theorem Scalar.translate (lo : Scalar P ν) (hf : FullProjection P)
    (hs : ∃ i, shear P (P i) = true) (hd : Diagonal P) (h : mass (markWeight P) u = 0) :
    Translates P (u.flatMap P)
      (fun n => if n = 0 then parity (u.flatMap P) else ν && parity (u.flatMap P)) := by
  intro xs
  induction xs generalizing u with
  | nil => rfl
  | cons x xs ih =>
    have next := ih ((Fourth.mark_count hf hs hd u x).trans h)
    rw [← sweep_stripe,lo.step h] at next
    rw [run,next]
    cases ν <;> simp

private def supported (B C : Fin 3) (w : List (Fin 3)) := ∀ i ∈ w, i = B ∨ i = C

/-- On a word over B and C the transfer sums the second flips of the
    tokens. The shear is the parity of the number of occurrences of B. -/
private theorem lower_sum {B C : Fin 3}
    (hb : shear P (P B) = false) (hc : shear P (P C) = false)
    (rb : parity (P B) = true) (rc : parity (P C) = false)
    {w : List (Fin 3)} (hw : supported B C w) :
    transfer P (second P) w =
      ((parity w && second P (P C)) ^^
        (shear P w && (second P (P B) ^^ second P (P C)))) := by
  have clean (u) (hu : supported B C u) (x) : shear P (sweep P x u) = false := by
    unfold supported at hu
    induction u generalizing x with
    | nil => rfl
    | cons i u ih =>
      rw [List.forall_mem_cons] at hu
      specialize ih hu.2
      rcases hu.1 with rfl | rfl <;> cases x <;> simp [sweep,shear_append,hb,hc,ih]
  unfold supported at hw
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.forall_mem_cons] at hw
    have sum : transfer P (second P) (i :: w) =
        (second P (P i) ^^ transfer P (second P) w) := by
      simp only [transfer,sweep,Bool.false_eq_true,ite_false,ite_true,Primitive.second_mul,
        clean w hw.2,Bool.and_false,Bool.xor_false,Bool.xor_assoc]
      rw [Bool.xor_comm (second P (sweep P true w))]
    have sh : shear P (i :: w) = (parity (P i) ^^ shear P w) := by
      rw [show i :: w = [i] ++ w from rfl,shear_append]
      simp [shear,sweep]
    rw [sum,ih hw.2,parity_cons,sh]
    rcases hw.1 with rfl | rfl
    · rw [rb]
      exact (by decide : ∀ a b u v : Bool,
        (u ^^ ((a && v) ^^ (b && (u ^^ v)))) =
        ((!a && v) ^^ ((true ^^ b) && (u ^^ v)))) _ _ _ _
    · rw [rc]
      exact (by decide : ∀ a b u v : Bool,
        (v ^^ ((a && v) ^^ (b && (u ^^ v)))) =
        ((!a && v) ^^ ((false ^^ b) && (u ^^ v)))) _ _ _ _

end LowerRows

/-- The even lower token is trivial. The other translates by a pulse
    or by the constant one stream. -/
theorem diagonal_lower {P : Table (Fin 3)}
    (hf : FullProjection P) (hd : Diagonal P)
    (A B C : Fin 3) (cover : ∀ i, i = A ∨ i = B ∨ i = C)
    (ha : shear P (P A) = true) (hb : shear P (P B) = false)
    (hc : shear P (P C) = false) (rb : parity (P B) = true) (rc : parity (P C) = false) :
    Translates P (P C) zero ∧ ∃ ν : Bool, Translates P (P B) (fun n => if n = 0 then true else ν) := by
  have sub (i) (hi : shear P (P i) = false) : LowerRows.supported B C (P i) := by
    intro j hj
    have h := diagonal_no_marks hf ⟨A,ha⟩ hd hi j hj
    rcases cover j with he | he
    · simp [he,ha] at h
    · exact he
  have hB := sub B hb
  have hC := sub C hc
  let v := second P (P C)
  have lower (i) (hi : LowerRows.supported B C (P i)) (hs : shear P (P i) = false) :
      Fourth.lift P v (P i) = 0 := by
    simp [Fourth.lift,LowerRows.lower_sum hb hc rb rc hi,hs,v,Bool.and_comm]
  have e : v = false := by
    apply Fourth.correction_zero hf ⟨A,ha⟩ hd (n := Fourth.lift P v (P A))
    intro i
    rcases cover i with rfl | rfl | rfl
    · simp [markWeight,ha]
    · simp [lower _ hB hb,markWeight,hb]
    · simp [lower _ hC hc,markWeight,hc]
  have lo : LowerRows.Scalar P (second P (P B)) := by
    intro i hi
    rcases cover i with rfl|rfl|rfl
    · simp [ha] at hi
    · simp [rb]
    · simpa [rc] using e
  have tr := fun {u} => lo.translate hf ⟨A,ha⟩ hd (u := u)
  refine ⟨?_,second P (P B),?_⟩
  · change Translates P (P C) (fun _ => false)
    simpa [rc] using tr (u := [C]) (by simp [markWeight,hc])
  · simpa [rb] using tr (u := [B]) (by simp [markWeight,hb])

/-- The earlier disjunction follows from the stronger conclusion. -/
theorem lower_dichotomy {P : Table (Fin 3)} (hf : FullProjection P) (hd : Diagonal P)
    (A B C : Fin 3) (cover : ∀ i, i = A ∨ i = B ∨ i = C)
    (ha : shear P (P A) = true) (hb : shear P (P B) = false)
    (hc : shear P (P C) = false) (rb : parity (P B) = true) (rc : parity (P C) = false) :
    (P B = [C] ∧ P C = [B,B]) ∨
      (Translates P (P C) zero ∧ ∃ ν : Bool, Translates P (P B) (fun n => if n = 0 then true else ν)) := by
  exact Or.inr (diagonal_lower hf hd A B C cover ha hb hc rb rc)

end ClockSpectra
