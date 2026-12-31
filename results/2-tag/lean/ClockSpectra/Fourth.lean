import ClockSpectra.Marks
import ClockSpectra.Primitive

/-!
# Lifting the shear modulo four

The transfer of the second flip has defect equal to the binary carry
from adding two shear bits. Adding any character to that transfer gives
the high bit of a homomorphism modulo four. Lower factors
with both bits zero can be deleted. With a single mark type the result
is determined by the number of marks, which every section preserves.
-/
namespace ClockSpectra
namespace Fourth
variable {α : Type} {P : Table α}

/-- The high bit is the sum of the two second flips, corrected by t times
    the first flip. -/
def lift (P : Table α) (t : Bool) (u : List α) : Nat :=
  (shear P u).toNat + 2 * (transfer P (second P) u ^^ (t && parity u)).toNat

private theorem carry (hd : Diagonal P) (u : List α) (x : Bool) (w : List α) :
    transfer P (second P) (u ++ sweep P x w) =
      (transfer P (second P) u ^^ transfer P (second P) (sweep P x w) ^^
        (shear P u && shear P (sweep P x w))) := by
  have distribute : ∀ a b c x y z : Bool, ((a ^^ b ^^ c) ^^ (x ^^ y ^^ z)) =
      ((a ^^ x) ^^ (b ^^ y) ^^ (c ^^ z)) := by decide
  unfold transfer
  rw [sweep_append, sweep_append, Primitive.second_mul, Primitive.second_mul,
      hd, hd, distribute, ← Bool.and_xor_distrib_right]
  unfold shear
  cases parity u <;> simp [Bool.xor_comm]

theorem lift_add (hd : Diagonal P) (t : Bool) (u v : List α) :
    lift P t (u ++ v.flatMap P) = (lift P t u + lift P t (v.flatMap P)) % 4 := by
  rw [← sweep_double P false v,lift,carry hd,parity_append,shear_append,lift,lift]
  exact (by decide : ∀ b c a e f d s : Bool,
    (b ^^ e).toNat + 2 * (c ^^ f ^^ (b && e) ^^ (s && (a ^^ d))).toNat =
      (b.toNat + 2 * (c ^^ (s && a)).toNat + (e.toNat + 2 * (f ^^ (s && d)).toNat)) % 4)
    _ _ _ _ _ _ _

/-- Deleting unmarked factors preserves both bits. This only requires
that their corrected high bit vanish. The marked factors may be distinct. -/
theorem lift_filter (hd : Diagonal P) {t : Bool}
    (h : ∀ i, shear P (P i) = false → lift P t (P i) = 0) (w : List α) :
    lift P t (w.flatMap P) = lift P t ((w.filter (fun i => shear P (P i))).flatMap P) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.flatMap_cons,lift_add hd,ih,List.filter_cons]
    cases hi : shear P (P i)
    · rw [ite_eq_right (by decide),h i hi]
      have hz : lift P t [] = 0 := by simp [lift,transfer,shear,second,sweep]
      rw [← hz,← lift_add hd,List.nil_append]
    · rw [ite_eq_left rfl,List.flatMap_cons,lift_add hd]

theorem lift_count (hd : Diagonal P) {t : Bool} {n : Nat}
    (h : ∀ i, lift P t (P i) = n * markWeight P i) (w : List α) :
    lift P t (w.flatMap P) = n * mass (markWeight P) w % 4 := by
  induction w with
  | nil => simp [lift,transfer,shear,second,sweep]
  | cons i w ih =>
    rw [List.flatMap_cons,lift_add hd,h,ih,mass_cons,Nat.mul_add,Nat.add_mod_mod]

private theorem stripe_join (x : Bool) (u v : List α) :
    stripe x (u ++ v) = stripe x u ++ stripe (x ^^ parity u) v := by
  induction u generalizing x with
  | nil => simp [stripe]
  | cons i u ih => cases x <;> simp [stripe,ih]

theorem mark_count {P : Table (Fin 3)} (hf : FullProjection P)
    (hs : ∃ i, shear P (P i) = true) (hd : Diagonal P) (w : List (Fin 3)) (x : Bool) :
    mass (markWeight P) (stripe x (w.flatMap P)) = mass (markWeight P) w := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.flatMap_cons,stripe_join,mass_append,diagonal_mark_stripe hf hs hd,ih,mass_cons]

private theorem on_translation (t : Bool) {u : List α} {m : Mask} (hu : Translates P u m) :
    lift P t u = 2 * (t && m 0).toNat := by
  have he (x : Bool) : second P (sweep P x u) = m 2 := hu [x,false]
  have root : parity u = m 0 := hu []
  simp [lift,transfer,he,root,shear_translates hu]

/-- A lift determined by the mark count is invariant on sections. On
    translations it is twice the corrected first flip. -/
theorem correction_zero {P : Table (Fin 3)} (hf : FullProjection P)
    (hs : ∃ i, shear P (P i) = true) (hd : Diagonal P) {t : Bool} {n : Nat}
    (h : ∀ i, lift P t (P i) = n * markWeight P i) : t = false := by
  obtain ⟨m,⟨w,hw⟩,h₁,h₂⟩ := hf false true
  have same (u : List (Fin 3)) :
      lift P t (sweep P false (u.flatMap P)) = lift P t (u.flatMap P) := by
    rw [sweep_stripe,lift_count hd h,lift_count hd h,mark_count hf hs hd]
  have eq := same (stripe false w)
  have v := realizes_step hw false
  rw [← sweep_stripe,on_translation _ (realizes_step v false).2,on_translation _ v.2] at eq
  cases t <;> simp_all [shift]
end Fourth
end ClockSpectra
