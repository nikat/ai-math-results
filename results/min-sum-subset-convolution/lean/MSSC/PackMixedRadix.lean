import MSSC.PackAccessVector
import MSSC.PackMixedRadixWord

/-! A product of variable radices is computed by one bounded-width
fold. For any desired digit we stop the same fold at its position,
then use a quotient and a remainder. -/
namespace MSSC.Edition2.Radix

variable {I J : Type} {S : Scope I} {D : Scope J} {q : J → I}
    {n : I → Nat} {u : ∀ i, Fin (n i) → Nat} {K : Nat}

structure Input (S : Scope I) {n : I → Nat} (u : ∀ i, Fin (n i) → Nat) (K : Nat) : Prop where
  count : Reads S n
  cap : Poly S.n n
  radix : Reads (S.pick n) (fun a => u a.1 a.2)
  bound : ∀ i j, u i j ≤ K

namespace Input
variable (h : Input S u K)
include h

theorem grow (ctx : Extends S D q) : Input D (fun i => u (q i)) K := by
  have len := h.count.grow ctx
  refine ⟨len,h.cap.grow ctx,?_,fun i => h.bound (q i)⟩
  exact h.radix.useCursor (j:=fun a => a.2)
    (ctx.trans (View.pick D (fun i => n (q i))).extendsTo) len.index

theorem read_radix (j : ∀ i, Fin (n i)) (digit : Reads S (fun i => (j i).val)) :
    Reads S (fun i => u i (j i)) :=
  h.radix.useCursor (j:=j) (View.pre S id).extendsTo digit

theorem read_stride {k : I → Nat} (count : Reads S k) (stop : ∀ i, k i ≤ n i) :
    Reads S (fun i => stride (u i) (k i)) := by
  let d := fun i j => (stride (u i) j : Int)
  have init : Read S (fun i => d i 0) := by
    simpa only [d,stride_zero,Int.natCast_one] using Read.literal S 1
  apply Read.fold (d:=d) count (h.cap.le stop) init
  let j := fun a : Cursor k => (⟨a.2.val,Nat.lt_of_lt_of_le a.2.isLt (stop a.1)⟩ : Fin (n a.1))
  have base := h.radix.useCursor (j:=j) (View.fold S k d).extendsTo (Read.fold_index count d)
  have small : Short (fun a : Cursor k => S.n a.1) (fun a => d a.1 a.2.val) := by
    apply short_of_power (((Poly.const S.n K).mul h.cap).pre (fun a : Cursor k => a.1))
    intro a
    have le := Nat.le_of_lt (j a).isLt
    change stride (u a.1) (j a).val ≤ 2^(K*n a.1)
    rw [Nat.pow_mul]
    apply Nat.le_trans (stride_le (h.bound a.1) le)
    exact Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) le)
  apply ((Read.acc (S:=S) (d:=d) small).mul base).congr
  intro a
  exact (Int.natCast_mul ..).symm.trans (congrArg Int.ofNat (stride_step (u a.1) (j a)).symm)

theorem read_size : Reads S (fun i => size (u i)) :=
  (h.read_stride h.count (fun _ => Nat.le_refl _)).congr fun _ => stride_size _

theorem read_unindex (z : ∀ i, Fin (size (u i))) (idx : Reads S (fun i => (z i).val))
    (j : ∀ i, Fin (n i)) (digit : Reads S (fun i => (j i).val)) :
    Reads S (fun i => (unindex (z i) (j i)).val) :=
  (idx.div (h.read_stride digit (fun i => Nat.le_of_lt (j i).isLt))).mod (h.read_radix j digit)

end Input
end MSSC.Edition2.Radix
