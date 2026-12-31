import MSSC.FuseCore
import MSSC.KronGenerate

/-! A single integral rank witness gives a fixed command for words
of every length. Pad the prefix to one full extra block if needed. -/
namespace MSSC.RAM.Flow.FuseK
open Kron HistK RingK SliceK FoldK

variable {p q s r b n Q u k w A B M L E H W x a c j h β : Nat}
variable {F : Factor p q s r} {T : Tensor3 p q s}

variable {d e J : Nat} {a₀ : Fin p} {b₀ : Fin q} {c₀ : Fin s} {plan : Plan p q s k}

def packWord (hk : 0 < k) (a₀ : Fin p) (x : Word p n) : Word (p^k) (n/k+1) :=
  Kron.group (pad (round_lengths hk n).2.1 a₀ x)

theorem pack_coeff (hk : 0 < k) (one : T a₀ b₀ c₀ = 1)
    (x : Word p n) (y : Word q n) (z : Word s n) :
    Tensor.product (n/k+1) (fun i => tensorBlock k T
        (packWord hk a₀ x i) (packWord hk b₀ y i) (packWord hk c₀ z i)) =
      Tensor.product n (fun i => T (x i) (y i) (z i)) := by
  unfold tensorBlock
  rw [product_unpack T (fun i => unindex (packWord hk a₀ x i))
    (fun i => unindex (packWord hk b₀ y i)) (fun i => unindex (packWord hk c₀ z i))]
  change Tensor.product (k*(n/k+1)) (fun i => T
    (ungroup (packWord hk a₀ x) i) (ungroup (packWord hk b₀ y) i)
    (ungroup (packWord hk c₀ z) i)) = _
  simp only [packWord,ungroup_group,product_pad one]

theorem fits_positive (one : T a₀ b₀ c₀ = 1) (ok : Tensor.Represents T plan) :
    0 < plan.length := by
  have e := ok (fun _ => a₀) (fun _ => b₀) (fun _ => c₀)
  have prod (k : Nat) : Tensor.product k (fun _ => T a₀ b₀ c₀) = 1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Tensor.product,ih,one,Int.one_mul]
  rw [prod] at e
  cases plan with
  | nil => simp at e
  | cons => simp

theorem factors_exact (ok : Tensor.Represents T plan) :
    (factors plan).Exact (tensorBlock k T) :=
  blockFactor_exact ok unindex unindex unindex

theorem padded_volume (hk : 0 < k) (budget : 0 < J) (hp : p ≤ J) (hq : q ≤ J) (hs : s ≤ J)
    (fits : plan.length ≤ J^k) :
    volume (p^k) (q^k) (s^k) plan.length (n/k+1) ≤ J^k*J^n := by
  have := Nat.pow_le_pow_left hp k
  have := Nat.pow_le_pow_left hq k
  have := Nat.pow_le_pow_left hs k
  exact Nat.le_trans (Nat.pow_le_pow_left (by omega) _) (round_power hk budget n)

end MSSC.RAM.Flow.FuseK
