import MSSC.DonorEval
import MSSC.PackPolynomial

/-! Keep the power of two from every letter, including each padded
position, through the suffix and cyclic equality filter. -/
namespace MSSC.RAM.Flow.FuseK
open Kron HistK RingK SliceK FoldK MSSC.Pack
variable {p q s b n k d : Nat} {T : Tensor3 p q s}
  {a₀ : Fin p} {b₀ : Fin q} {c₀ : Fin s} {plan : Plan p q s k}

def scale (d : Nat) (T : Tensor3 p q s) : Tensor3 p q s :=
  fun a b c => (2:Int)^d * T a b c

theorem product_scale (d n : Nat) (f : Fin n → Int) :
    Tensor.product n (fun i => (2:Int)^d * f i) = (2:Int)^(d*n) * Tensor.product n f := by
  induction n with
  | zero => simp [Tensor.product]
  | succ n ih =>
    rw [Tensor.product,Tensor.product,ih,Nat.mul_succ,Int.pow_add]
    ac_rfl

theorem scaled_positive (one : T a₀ b₀ c₀ = 1) (ok : Tensor.Represents (scale d T) plan) :
    0 < plan.length := by
  have e := ok (fun _ => a₀) (fun _ => b₀) (fun _ => c₀)
  have prod (k : Nat) : 0 < Tensor.product k (fun _ => scale d T a₀ b₀ c₀) := by
    induction k with
    | zero => exact Int.zero_lt_one
    | succ k ih =>
      rw [Tensor.product]
      exact Int.mul_pos ih (by rw [scale,one,Int.mul_one]; exact Int.pow_pos (by decide))
  cases plan with
  | nil =>
    have h := prod k
    rw [← e] at h
    contradiction
  | cons => simp

theorem scaled_pack_coeff (hk : 0 < k) (one : T a₀ b₀ c₀ = 1)
    (x : Word p n) (y : Word q n) (z : Word s n) :
    Tensor.product (n/k+1) (fun i => tensorBlock k (scale d T)
        (packWord hk a₀ x i) (packWord hk b₀ y i) (packWord hk c₀ z i)) =
      (2:Int)^(d*k*(n/k+1)) * Tensor.product n (fun i => T (x i) (y i) (z i)) := by
  rw [← pack_coeff hk one x y z]
  unfold tensorBlock scale
  simp only [product_scale]

variable {xs : List (Raw p n b (n/k+1))} {ys : List (Raw q n b (n/k+1))}

private theorem mul_sum {X : Type} (l : List X) (t : Int) (f : X → Int) :
    t * (l.map f).sum = (l.map fun x => t * f x).sum := (mul_accum l t f).symm

theorem scaled_bundle_eq (hk : 0 < k) (one : T a₀ b₀ c₀ = 1) (Q : Nat)
    (z : Word s n) (o : Word (2^b) (n/k+1)) (target : Int) :
    filtered Q (tensorBlock k (scale d T)) (xs.map (bundle hk a₀)) (ys.map (bundle hk b₀))
      (packWord hk c₀ z) o target = (2:Int)^(d*k*(n/k+1))*rawSum Q T xs ys z o target := by
  simp only [filtered,rawSum,List.map_map,Function.comp_def,bundle,scaled_pack_coeff hk one]
  rw [mul_sum]
  apply accum_congr
  intro x _
  rw [mul_sum]
  apply accum_congr
  intro y _
  split
  · ac_rfl
  · simp

end MSSC.RAM.Flow.FuseK
