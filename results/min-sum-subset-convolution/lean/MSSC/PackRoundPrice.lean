import MSSC.PackRoundRAM
import MSSC.FloorFilterSearch

/-! The same arena serves all trials of all coordinates. Only a
sublinear number of extra exponent bits is charged for the search. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter

def factor (n B : Nat) := (512 * (B+1) * (B+h n+5))^2

theorem square_bound (n B : Nat) :
    trialsPerStep n B ≤ factor n B * 2^(2*h n) := by
  have u := range_bound B (h n)
  have d : side n B ≤ 512 * (B+1) * (B+h n+5) * 2^h n := by
    apply Nat.le_trans u
    rw [Nat.pow_add,show (512:Nat) = 64*2^3 from rfl]
    exact Nat.le_of_eq (by ac_rfl)
  rw [trialsPerStep,←Nat.pow_two]
  apply Nat.le_trans (Nat.pow_le_pow_left d 2)
  rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_comm (h n),factor]
  exact Nat.le_refl _

theorem price_bound (n B T J : Nat) :
    (price n B T+1)*J ≤ ((2*factor n B+1)*J)*((T+1)*2^(2*h n)+1) := by
  rw [Nat.mul_right_comm (2*factor n B+1) J]
  apply Nat.mul_le_mul_right
  have w := Nat.mul_le_mul (show T+T+1 ≤ (T+1)*2 by omega) (square_bound n B)
  have eq : (T+1)*2*(factor n B * 2^(2*h n)) =
      (2*factor n B)*((T+1)*2^(2*h n)) := by ac_rfl
  rw [eq] at w
  rw [price,Nat.succ_mul (2*factor n B),Nat.mul_succ (2*factor n B)]
  omega

theorem search_loss : Schedule.Sublinear (fun n => 2*h n) := sublinear.scale 2

variable {I : Type} {S : Scope I} {n B K J H T : I → Nat} {f : I → Evaluator}

theorem factor_poly (small : Poly S.n n) (bnd : Poly S.n B) :
    Poly S.n (fun i => factor (n i) (B i)) := by
  have a : Poly S.n (fun i => h (n i)) := (small.add (.const _ 1)).le fun _ => h_le _
  exact (((Poly.const _ 512).mul (bnd.add (.const _ 1))).mul
    ((bnd.add a).add (.const _ 5))).pow 2

theorem length_poly (small : Poly S.n n) (u : ∀ i, (K i).log2 ≤ n i) :
    Poly S.n (fun i => jMax (n i) (K i)) :=
  (small.add (.const _ 2)).le fun i =>
    Nat.le_trans (rounds_le (u i)) (Nat.succ_le_succ (h_le _))

theorem charged (size : Reads S n) (small : Poly S.n n)
    (b : Reads S B) (bnd : Poly S.n B) (p : ∀ i, 0 < B i)
    (addr : Reads S S.h) (room : ∀ i, S.h i < H i)
    (cnt : Reads S J) (cap : Poly S.n J) (job : Worker S n B J H T f) :
    Scratch S H (fun i => ↑(rcode (n i) (B i) (f i) (J i)))
      (fun i => (T i+1)*2^(2*h (n i))) :=
  (program size small b p addr room cnt cap job).reprice
    ((((Poly.const _ 2).mul (factor_poly small bnd)).add (.const _ 1)).mul cap)
    (fun _ => price_bound ..)

end MSSC.Edition2.Rounds
