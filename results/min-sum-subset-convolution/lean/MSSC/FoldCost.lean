import MSSC.FoldProduct
import MSSC.CyclicRates

/-! Bound the complete RAM product by the output grid volume times a
linear function of the digit count. The final estimate includes extra
room for computing dimensions and traversing the buffers. -/
namespace MSSC.RAM.Flow.FoldK
open Cyclic

def allowance (r : Nat) := SliceK.perEntry r r (size r) (size r) + 256

theorem product_cost {r d Q : Nat} (hr : 0 < r) (fits : Q ≤ r^d) :
    productCost r d Q ≤ allowance r * (d+1) * (size r)^d := by
  let V := (size r)^d
  let c := SliceK.perEntry r r (size r) (size r)
  have large := Nat.lt_of_lt_of_le hr (size_ge r)
  have volume : 0 < V := Nat.pow_pos large
  have inside : r^d ≤ V := Nat.pow_le_pow_left (size_ge r) d
  have linear := Nat.le_mul_of_pos_right d volume
  have core : SliceK.cost r r (size r) (size r) d ≤ d*(V*c+51)+9*V+33 :=
    SliceK.cost_le hr hr large (Nat.le_of_eq (volume_eq r d))
  rw [Nat.mul_add d (V*c)] at core
  unfold productCost multiplyCost finishCost scatterCost
  change 10*(r^d-Q)+12+SliceK.cost r r (size r) (size r) d +
    (V*(10*d+22)+3+4*d+12*Q+13) ≤ (c+256)*(d+1)*V
  rw [Nat.mul_comm V (10*d+22), Nat.add_mul (10*d), Nat.mul_assoc 10 d,
    Nat.mul_comm (c+256) (d+1), Nat.mul_assoc (d+1), Nat.add_mul c, Nat.mul_comm c V,
    Nat.succ_mul d, Nat.mul_add d, Nat.mul_left_comm d 256]
  omega

def workDegree (b a : Nat) := 5*b+2*a+50+allowance (2^a)

private theorem depth_plus {n β Q e b : Nat} (pos : 0 < Q) (he : e ≤ n)
    (limit : Q ≤ (n+β+2)^b * 2^e) (a : Nat) :
    depth a Q + 1 ≤ (b+1)*(n+β+2) := by
  let P := n+β+2
  have log : Q.log2 ≤ b*P+e := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [Nat.pow_add, Nat.mul_comm b P, Nat.pow_mul]
    exact Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.le_trans limit
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) b)))
  rw [Nat.succ_mul, depth]
  have := Nat.div_le_self Q.log2 a
  unfold P at log
  omega

theorem product_rate {n β Q e b a : Nat} (pos : 0 < Q) (ha : 0 < a) (he : e ≤ n)
    (limit : Q ≤ (n+β+2)^b * 2^e) :
    let d := depth a Q
    productCost (2^a) d Q + 100*((b+1)*(n+β+2)+a+10) + 8*(size (2^a))^d ≤
      (n+β+2)^workDegree b a * 2^(e+n/a) := by
  intro d
  let P := n+β+2
  let V := (size (2^a))^d
  let D := allowance (2^a)
  let M := P^(4*b+2*a+30) * 2^(e+n/a)
  let Y := P^(D+(b+1)) * M
  have base : 2 ≤ P := by unfold P; omega
  have pp : 0 < P := by omega
  have one : 0 < M := Nat.mul_pos (Nat.pow_pos pp) (Nat.two_pow_pos _)
  have grid : V ≤ M := by
    have h := storage_rate pos ha he limit
    unfold Kron.Factor.storage at h
    change (size (2^a))^(depth a Q) ≤ (n+β+2)^(4*b+2*a+30) * 2^(e+n/a)
    omega
  have n_le (k : Nat) : k+1 ≤ P^k :=
    Nat.le_trans Nat.lt_two_pow_self (Nat.pow_le_pow_left base k)
  have blocks : (b+1)*P ≤ P^(b+1) := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul_right _ (n_le b)
  have digits : d+1 ≤ P^(b+1) := Nat.le_trans (depth_plus pos he limit a) blocks
  have cost : productCost (2^a) d Q ≤ Y := by
    apply Nat.le_trans (product_cost (Nat.two_pow_pos a) (depth_fits ha Q))
    unfold Y
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_of_succ_le (n_le D)) digits) grid
  have large : M ≤ Y := Nat.le_mul_of_pos_left _ (Nat.pow_pos pp)
  have term : (b+1)*P ≤ Y := Nat.le_trans blocks
    (Nat.le_trans (Nat.pow_le_pow_right pp (show b+1 ≤ D+(b+1) by omega))
      (Nat.le_mul_of_pos_right _ one))
  have width : a ≤ M := Nat.le_trans (Nat.le_of_succ_le (n_le a))
    (Nat.le_trans (Nat.pow_le_pow_right pp (show a ≤ 4*b+2*a+30 by omega))
      (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  change productCost (2^a) d Q + 100*((b+1)*P+a+10) + 8*V ≤ P^workDegree b a * 2^(e+n/a)
  calc
    _ ≤ 2^11 * Y := by omega
    _ ≤ P^11 * Y := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left base 11)
    _ ≤ _ := by
      unfold Y M
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]
      apply Nat.mul_le_mul_right
      apply Nat.pow_le_pow_right pp
      unfold D workDegree
      omega

end MSSC.RAM.Flow.FoldK
