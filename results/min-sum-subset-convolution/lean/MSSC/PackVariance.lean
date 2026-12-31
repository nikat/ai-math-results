import MSSC.PackStrip

/-! Successively rotate one row. The shift with the smallest
collision sum has no more collisions than the mean of the q shifts.
The sum of all three variances grows by at most q per row. -/
namespace MSSC.Edition2.Rows
open Covering

def norm (v : Tint → Nat) := colour (fun c => v c ^ 2)

def prod (v w : Tint → Nat) := colour (fun c => v c * w c)

def energy (q r : Nat) (p : Nat → Nat) (f : Nat → Tint) :=
  nsum (fun j => norm (lane q r p f j)) q

def overlap (q r : Nat) (p : Nat → Nat) (f : Nat → Tint) (s : Nat) :=
  nsum (fun j => prod (lane q r p f j) (unit (f (r*q+(j+s)%q)))) q

theorem norm_unit (a : Tint) : norm (unit a) = 1 := by
  simp only [norm,unit_sq,unit_one]

theorem square_add (a b : Nat) : (a+b)^2 = a^2+2*(a*b)+b^2 := by
  simp only [Nat.pow_two,Nat.mul_add,Nat.add_mul,Nat.mul_comm b a]
  omega

theorem norm_add (v w : Tint → Nat) :
    norm (fun c => v c + w c) = norm v + 2*prod v w + norm w := by
  simp only [norm,square_add,colour_add,colour_mul,prod]

theorem energy_inc (q r s : Nat) (p : Nat → Nat) (f : Nat → Tint) :
    energy q (r+1) (extend p r s) f =
      energy q r p f + 2*overlap q r p f s + q := by
  unfold energy
  simp only [show ∀ j, lane q (r+1) (extend p r s) f j =
    fun c => lane q r p f j c + unit (f (r*q+(j+s)%q)) c from
    fun j => funext (extend_lane q r s p f j),
    norm_add,norm_unit,sum_add,sum_mul,sum_const,Nat.mul_one,overlap]

theorem overlap_sum (q r : Nat) (p : Nat → Nat) (f : Nat → Tint)
    (hp : ∀ t, t<r → p t<q) :
    nsum (overlap q r p f) q = prod (total q r f) (block q r f) := by
  unfold overlap prod
  rw [sum_swap]
  have eq : ∀ j, j<q →
      nsum (fun s => colour (fun c => lane q r p f j c * unit (f (r*q+(j+s)%q)) c)) q =
      colour (fun c => lane q r p f j c * block q r f c) := by
    intro j hj
    rw [sum_colour]
    apply congrArg colour
    funext c
    rw [sum_mul]
    apply congrArg (lane q r p f j c * ·)
    unfold block
    rw [← sum_shift (fun k => unit (f (r*q+k)) c) hj]
    exact nsum_congr fun s _ => by rw [Nat.add_comm j s]
  rw [nsum_congr eq,sum_colour]
  simp only [mul_sum,lane_sum q r p f _ hp]

theorem variance (q r : Nat) (f : Nat → Tint) (pos : 0 < q) :
    ∃ p, (∀ t, t<r → p t<q) ∧
      q * energy q r p f ≤ norm (total q r f) + q*(r*q) := by
  induction r with
  | zero =>
    refine ⟨fun _ => 0,fun t h => by omega,?_⟩
    simp [energy,lane,total,norm,colour,sum_const,nsum]
  | succ r ih =>
    obtain ⟨p,hp,old⟩ := ih
    obtain ⟨s,lt,hs⟩ := exists_mean pos (overlap q r p f)
    rw [overlap_sum q r p f hp] at hs
    refine ⟨extend p r s,fun t h => ?_,?_⟩
    · unfold extend
      split
      · exact lt
      · exact hp t (by omega)
    · rw [energy_inc,show total q (r+1) f = fun c => total q r f c + block q r f c from
        funext (total_inc q r f),norm_add,Nat.succ_mul r q,Nat.mul_add,Nat.mul_add,
        Nat.mul_left_comm q 2,Nat.mul_add q (r*q)]
      omega

end MSSC.Edition2.Rows
