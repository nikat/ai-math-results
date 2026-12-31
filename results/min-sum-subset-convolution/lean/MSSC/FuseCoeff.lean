import MSSC.FuseFactor
import MSSC.FuseLayers
import MSSC.FuseSuffix
import MSSC.HistCore

/-! Append a fixed number of binary coordinates to every tensor letter.
A union at the requested weight is a disjoint union. -/
namespace MSSC.RAM.Flow.FuseK
open Kron HistK RingK SliceK FoldK

variable {p q s r b n Q u k w A B M L E H W x a c j h β : Nat}
variable {F : Factor p q s r} {T : Tensor3 p q s}

def paired (x : Word p n) (mask : Word (2^b) n) : Word (p*2^b) n :=
  fun i => pairFin (x i) (mask i)

instance (x y z : Word (2^b) n) : Decidable (suffixDisjoint x y z) := by
  unfold suffixDisjoint
  infer_instance

private theorem gate (n : Nat) (f : Fin n → Int) (P : Fin n → Prop) [DecidablePred P] :
    Tensor.product n (fun i => f i * (if P i then 1 else 0)) =
      if ∀ i, P i then Tensor.product n f else 0 := by
  induction n with
  | zero => rw [ite_eq_left (fun i => Fin.elim0 i)]; rfl
  | succ n ih =>
    rw [Tensor.product,ih (fun i => f i.castSucc) (fun i => P i.castSucc)]
    have all : (∀ i, P i) ↔ (∀ i : Fin n, P i.castSucc) ∧ P (Fin.last n) :=
      ⟨fun h => ⟨fun i => h _,h _⟩,fun h => Fin.lastCases h.2 h.1⟩
    by_cases h : ∀ i : Fin n, P i.castSucc <;>
      by_cases h' : P (Fin.last n) <;> simp [all,h,h',Tensor.product]

theorem coefficient (T : Tensor3 p q s) (x : Word p n) (y : Word q n) (z : Word s n)
    (l m o : Word (2^b) n) (weight : suffixWeight o = suffixWeight l + suffixWeight m) :
    Tensor.product n (fun i => tensorPair T (unionBlock b)
      (paired x l i) (paired y m i) (paired z o i)) =
    if suffixDisjoint l m o then Tensor.product n (fun i => T (x i) (y i) (z i)) else 0 := by
  simp only [paired,tensorPair_get,unionBlock_eq]
  rw [gate]
  have eq := suffixUnion_iff weight
  unfold suffixUnion bit at eq
  by_cases h : suffixDisjoint l m o
  · rw [ite_eq_left h,ite_eq_left (eq.mpr h)]
  · rw [ite_eq_right h,ite_eq_right (fun t => h (eq.mp t))]

private theorem max_product (x y z : Nat) : max x y * z = max (x*z) (y*z) := by
  rcases Nat.le_total x y with h | h
  · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.mul_le_mul_right z h)]
  · rw [Nat.max_eq_left h,Nat.max_eq_left (Nat.mul_le_mul_right z h)]

theorem volume_pair (p q s r b n : Nat) :
    volume (p*2^b) (q*2^b) (s*2^b) (r*2^b) n =
      volume p q s r n * 2^(b*n) := by
  unfold volume
  rw [Nat.pow_mul,←Nat.mul_pow]
  simp only [max_product]

end MSSC.RAM.Flow.FuseK
