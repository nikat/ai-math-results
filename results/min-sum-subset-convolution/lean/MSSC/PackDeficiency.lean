import MSSC.PackVariance

/-! A lower tail estimate on all three counts with integer arithmetic.
The choices of columns themselves can be encoded with q bits. -/
namespace MSSC.Edition2.Rows
open Covering

def gap (q : Nat) (v w : Tint → Nat) :=
  colour fun c => (v c - q*w c)^2

def bad (q r D : Nat) (p : Nat → Nat) (f : Nat → Tint) (j : Nat) : Bool :=
  decide ((q*D)^2 ≤ gap q (total q r f) (lane q r p f j))

theorem colour_mono {f g : Tint → Nat} (le : ∀ c, f c ≤ g c) :
    colour f ≤ colour g :=
  Nat.add_le_add (Nat.add_le_add (le 0) (le 1)) (le 2)

theorem colour_le (f : Tint → Nat) (c : Tint) : f c ≤ colour f := by
  have h : c=0 ∨ c=1 ∨ c=2 := by unfold Tint at *; omega
  unfold colour
  rcases h with rfl|rfl|rfl <;> omega

theorem gap_one (x y : Nat) : (x-y)^2 + 2*(x*y) ≤ x^2 + y^2 := by
  rcases Nat.le_total y x with h|h
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left,square_add,Nat.add_mul,Nat.mul_comm z y,Nat.pow_two y]
    omega
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (by omega),square_add x z,Nat.mul_add,Nat.pow_two x]
    omega

theorem gap_norm (q : Nat) (v w : Tint → Nat) :
    gap q v w + 2*(q * prod v w) ≤ norm v + q^2 * norm w := by
  unfold gap prod norm
  rw [← colour_mul,← colour_mul,← colour_add,← colour_mul,← colour_add]
  apply colour_mono
  intro c
  rw [← Nat.mul_pow,Nat.mul_left_comm q]
  exact gap_one _ _

theorem prod_sum (q r : Nat) (p : Nat → Nat) (f : Nat → Tint)
    (hp : ∀ t, t<r → p t<q) :
    nsum (fun j => prod (total q r f) (lane q r p f j)) q = norm (total q r f) := by
  unfold prod norm
  rw [sum_colour]
  simp only [sum_mul,lane_sum q r p f _ hp,Nat.pow_two]

theorem gap_sum (q r : Nat) (p : Nat → Nat) (f : Nat → Tint)
    (hp : ∀ t, t<r → p t<q)
    (var : q * energy q r p f ≤ norm (total q r f) + q*(r*q)) :
    nsum (fun j => gap q (total q r f) (lane q r p f j)) q ≤ q^2 * (r*q) := by
  have h := sum_mono (n:=q) fun j _ => gap_norm q (total q r f) (lane q r p f j)
  rw [sum_add,sum_add,sum_mul,sum_mul,prod_sum q r p f hp,sum_const,sum_mul] at h
  have v := Nat.mul_le_mul_left q var
  rw [Nat.mul_add,← Nat.mul_assoc,← Nat.mul_assoc q q,← Nat.pow_two] at v
  unfold energy at v
  omega

theorem few_bad (q r D : Nat) (f : Nat → Tint) (pos : 0 < q) :
    ∃ p, (∀ t, t<r → p t<q) ∧
      D^2 * nsum (fun j => (bad q r D p f j).toNat) q ≤ r*q := by
  obtain ⟨p,hp,var⟩ := variance q r f pos
  refine ⟨p,hp,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=2) pos)
  rw [← Nat.mul_assoc,← Nat.mul_pow,← sum_mul]
  apply Nat.le_trans _ (gap_sum q r p f hp var)
  apply sum_mono
  intro j _
  unfold bad
  by_cases h : (q * D) ^ 2 ≤ gap q (total q r f) (lane q r p f j) <;> simp [h]

theorem good_lane {q r D j : Nat} {p : Nat → Nat} {f : Nat → Tint}
    (good : bad q r D p f j = false) (c : Tint) :
    total q r f c < q*(lane q r p f j c + D) := by
  simp only [bad,decide_eq_false_iff_not] at good
  apply Nat.lt_of_not_ge
  intro ge
  apply good
  apply Nat.le_trans _ (colour_le _ c)
  apply Nat.pow_le_pow_left
  rw [Nat.mul_add] at ge
  omega

end MSSC.Edition2.Rows
