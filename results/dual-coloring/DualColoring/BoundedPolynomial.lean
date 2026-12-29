import DualColoring.BoundedRate

/-!
# Polynomial envelope for the two program grades

A polynomial loop can repeat a dense computation. The constructor for
a dense pass, in turn, accepts only a polynomial body. This distinction
keeps a single exponential factor in the rate of every program.
-/

namespace DualColoring.Uniform.Bounded

private def Envelope (b : Bool) (f : Nat → Nat → Nat) : Prop :=
  ∃ d : Nat, ∀ n k : Nat, k ≤ n → f n k ≤ (n+2)^d * (if b then 2^k else 1)

namespace Envelope

variable {b : Bool} {f g : Nat → Nat → Nat}

private theorem widen (h : Envelope false f) (b : Bool) : Envelope b f := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,fun n k hk => Nat.le_trans (h n k hk) (Nat.mul_le_mul_left _ ?_)⟩
  cases b
  · exact Nat.le_refl _
  · exact Nat.pow_pos (by decide)

private theorem constant (b : Bool) (m : Nat) : Envelope b (fun _ _ => m) := by
  refine widen ⟨m,fun n k _ => ?_⟩ b
  simp only [Bool.false_eq_true,↓reduceIte,Nat.mul_one]
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) _)

private theorem add (h : Envelope b f) (r : Envelope b g) :
    Envelope b (fun n k => f n k + g n k) := by
  obtain ⟨d,h⟩ := h
  obtain ⟨e,r⟩ := r
  refine ⟨max d e + 1,fun n k hk => Nat.le_trans (Nat.add_le_add (h n k hk) (r n k hk)) ?_⟩
  rw [← Nat.add_mul, Nat.pow_succ]
  refine Nat.mul_le_mul_right _ ?_
  have a := Nat.pow_le_pow_right (Nat.succ_pos (n+1)) (Nat.le_max_left d e)
  have c := Nat.pow_le_pow_right (Nat.succ_pos (n+1)) (Nat.le_max_right d e)
  refine Nat.le_trans (Nat.add_le_add a c) ?_
  rw [← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem loop (h : Envelope b f) (u : Nat) :
    Envelope b (fun n k => (n+2)^u * f n k) := by
  obtain ⟨d,h⟩ := h
  refine ⟨u+d,fun n k hk => ?_⟩
  rw [Nat.pow_add,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (h n k hk)

private theorem masks (h : Envelope false f) :
    Envelope true (fun n k => 2^k * f n k) := by
  obtain ⟨d,h⟩ := h
  refine ⟨d,fun n k hk => ?_⟩
  have a := h n k hk
  simp only [Bool.false_eq_true,↓reduceIte,Nat.mul_one] at a
  rw [Nat.mul_comm ((n+2)^d)]
  exact Nat.mul_le_mul_left _ a

private theorem twiceK : Envelope false (fun _ k => 2*k) := by
  refine ⟨2,fun n k hk => ?_⟩
  simp only [Bool.false_eq_true,↓reduceIte,Nat.mul_one,Nat.pow_two]
  exact Nat.mul_le_mul (by omega) (by omega)

end Envelope

open Envelope in
theorem Code.polynomial {b : Bool} (c : Code b) :
    ∃ d : Nat, ∀ n k : Nat, k ≤ n → c.rate n k ≤ (n+2)^d * (if b then 2^k else 1) := by
  change Envelope b (fun n k => c.rate n k)
  induction c with
  | arg | lit => exact constant _ 1
  | bound d => exact constant _ (d+2)
  | «calc» _ _ _ _ hx hy hz => exact (((constant _ 4).add hx).add hy).add hz
  | up _ hx => exact (constant _ 1).add (hx.widen true)
  | use _ _ hx hf => exact ((constant _ 2).add (hx.widen _)).add hf
  | save _ _ hx hf => exact ((constant _ 2).add hx).add hf
  | build d _ _ ha hf | map d _ _ ha hf =>
    exact ((constant _ (5+d)).add (ha.widen _)).add (((constant _ 5).add hf).loop d)
  | fold d _ _ _ ha hz hf =>
    exact (((constant _ (6+d)).add (ha.widen _)).add hz).add (((constant _ 5).add hf).loop d)
  | dense _ _ ht hf =>
    exact ((constant _ 5).add (ht.widen true)).add ((((constant _ 5).add twiceK).add hf).masks)

end DualColoring.Uniform.Bounded
