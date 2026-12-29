import ClockSpectra.Third
import ClockSpectra.Primitive

/-!
# The fourth-bit obstruction in the diagonal case

The transfer of the second flip has an additive defect given by the product
of the two shears. Its own transfer is a character. Cancelling both defects
on the zero section then produces a character detecting the exceptional pair.
-/

namespace ClockSpectra
variable {P : Table (Fin 3)}

namespace Fourth

private abbrev A := Fin 3
private def d (P : Table A) := transfer P (second P)
private def front (P : Table A) (w : List A) := d P (sweep P false w)
private def corrected (P : Table A) (t : Bool) (w : List A) :=
  front P w ^^ d P w ^^ (t && second P w)

private theorem distribute :
    ∀ a b c x y z : Bool, ((a ^^ b ^^ c) ^^ (x ^^ y ^^ z)) =
      ((a ^^ x) ^^ (b ^^ y) ^^ (c ^^ z)) := by decide

private theorem at_token (hd : Diagonal P) (i : A) (x : Bool) :
    shear P (sweep P x (P i)) = shear P (P i) := by
  simpa [sweep] using hd false [i] x

private theorem d_mul (hd : Diagonal P) (u : List A) (x : Bool) (w : List A) :
    d P (u ++ sweep P x w) =
      (d P u ^^ d P (sweep P x w) ^^ (shear P u && shear P (sweep P x w))) := by
  unfold d transfer
  rw [sweep_append, sweep_append, Primitive.second_mul, Primitive.second_mul,
      hd, hd, distribute, ← Bool.and_xor_distrib_right]
  unfold shear
  cases parity u <;> simp [Bool.xor_comm]

private theorem d_zero {u : List A} {m : Mask} (hu : Translates P u m) :
    d P u = false := by
  have he (x : Bool) : second P (sweep P x u) = m 2 := hu [x,false]
  simp [d,transfer,he]

private theorem transfer_zero {u : List A} {m : Mask} (hu : Translates P u m) :
    transfer P (d P) u = false := by
  have he (x : Bool) : d P (sweep P x u) = false :=
    d_zero (m := shift m) (fun xs => hu (x :: xs))
  simp [transfer,he]

private theorem transfer_char (hd : Diagonal P) : TokenCharacter P (transfer P (d P)) where
  empty := rfl
  step i x w := by
    unfold transfer
    rw [sweep_append, sweep_append, d_mul hd, d_mul hd,
      at_token hd, at_token hd, hd, hd, distribute, Bool.xor_self, Bool.xor_false]
    cases parity (P i) <;> simp [Bool.xor_comm]
  agrees f g := (transfer_zero f).trans (transfer_zero g).symm

private theorem front_mul (hd : Diagonal P) (t : Bool)
    (ht : ∀ x w, transfer P (d P) (sweep P x w) = (t && shear P (sweep P x w)))
    (i : A) (x : Bool) (w : List A) :
    front P (P i ++ sweep P x w) =
      (front P (P i) ^^ front P (sweep P x w) ^^
        (t && (parity (P i) && shear P (sweep P x w))) ^^
        (shear P (P i) && shear P (sweep P x w))) := by
  unfold front
  rw [sweep_append, d_mul hd, at_token hd, hd, Bool.false_xor]
  cases parity (P i)
  · simp
  · have h := ht x w
    unfold transfer at h
    rw [Bool.true_and, ← h]
    exact (by decide : ∀ a b c e : Bool,
      (a ^^ c ^^ e) = (a ^^ b ^^ (b ^^ c) ^^ e)) _ _ _ _

private theorem corrected_char (hd : Diagonal P) (t : Bool)
    (ht : ∀ x w, transfer P (d P) (sweep P x w) = (t && shear P (sweep P x w))) :
    TokenCharacter P (corrected P t) where
  empty := by simp [corrected,front,d,transfer,second,sweep]
  step i x w := by
    unfold corrected
    rw [front_mul hd t ht, d_mul hd, Primitive.second_mul,
      Bool.and_xor_distrib_left, Bool.and_xor_distrib_left]
    exact (by decide : ∀ a b c d e f p q : Bool,
      ((a ^^ b ^^ p ^^ q) ^^ (c ^^ d ^^ q) ^^ (e ^^ f ^^ p)) =
      ((a ^^ c ^^ e) ^^ (b ^^ d ^^ f))) _ _ _ _ _ _ _ _
  agrees {u v m} hu hv := by
    have he (w) (hw : Translates P w m) : corrected P t w = (t && m 1) := by
      have h : front P w = false :=
        d_zero (m := shift m) (fun xs => hw (false :: xs))
      simp [corrected,h,d_zero hw,show second P w = m 1 from hw [false]]
    exact (he u hu).trans (he v hv).symm

end Fourth

open Fourth in
/-- In the diagonal branch a copying letter cannot feed a double return. -/
theorem diagonal_exception (span : Spanned P) (hf : FullProjection P) (hd : Diagonal P)
    (B C : Fin 3) (hb : P B = [C]) (hc : P C = [B,B]) : False := by
  obtain ⟨t,ht⟩ := span.multiple hf (transfer_char hd) transfer_zero
  obtain ⟨r,s,he⟩ := span _ (corrected_char hd t ht)
  have projection (a b : Bool) : (t && b) = (r && a) := by
    obtain ⟨m,⟨w,hw⟩,h₁,h₂⟩ := hf a b
    have hu := (realizes_step hw false).2
    have hv := (realizes_step (realizes_step hw false) false).2
    have ha : parity (sweep P false w) = a := (hw.2 [false]).trans h₁
    have hc' : second P (sweep P false w) = b := (hw.2 [false,false]).trans h₂
    simpa [corrected,front,d_zero hu,d_zero hv,hc',ha,shear_translates hu] using he false w
  have h₁ : t = false := by simpa using projection false true
  have h₂ : r = false := by simpa using (projection true false).symm
  have hB := he false [B]
  simp [h₁,h₂,corrected,front,d,transfer,second,shear,sweep,hb,hc] at hB

end ClockSpectra
