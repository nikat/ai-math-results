import MSSC.RingMath
import MSSC.SliceBanks

/-! Cyclic products at all rank words. The two input transforms leave
the residues of a word contiguous. The result is stored with the word
index varying fastest, as required by the third transform. -/
namespace MSSC.RAM.Flow.RingK

open Kron SliceK

theorem conv_bound {Q w k : Nat} {f g : Fin Q → Int} (fits : Q ≤ 2^k)
    (hf : ∀ i, (f i).natAbs ≤ 2^w) (hg : ∀ i, (g i).natAbs ≤ 2^w) (i : Fin Q) :
    (Cyclic.convolution f g i).natAbs ≤ 2^(2*k+2*w) := by
  unfold Cyclic.convolution
  rw [Nat.two_mul k,Nat.two_mul w,Nat.pow_add,Nat.pow_add,Nat.pow_add,
    Nat.mul_assoc (2^k)]
  refine Nat.le_trans (sigma_bound _ _ _ ?_) (Nat.mul_le_mul_right _ fits)
  intro a
  refine Nat.le_trans (sigma_bound _ _ _ ?_) (Nat.mul_le_mul_right _ fits)
  intro b
  split
  · rw [Int.natAbs_mul]
    exact Nat.mul_le_mul (hf a) (hg b)
  · simp

def inter (Q N : Nat) (f g : Nat → Int) (i : Nat) : Int :=
  if h : i/N < Q then
    Cyclic.convolution (fun a => f (i%N*Q+a.val)) (fun b => g (i%N*Q+b.val)) ⟨i/N,h⟩
  else 0

variable {Q N w k p q s r n : Nat} {f g : Nat → Int}

theorem inter_get (f g : Nat → Int) {j : Nat} (hj : j < N) (i : Fin Q) :
    inter Q N f g (i.val*N+j) =
      Cyclic.convolution (fun a => f (j*Q+a.val)) (fun b => g (j*Q+b.val)) i := by
  have pos : 0 < N := by omega
  rw [Nat.mul_comm i.val N]
  simp [inter,Nat.mul_add_div pos,Nat.mod_eq_of_lt hj,Nat.div_eq_of_lt hj,i.isLt]

theorem inter_bound (fits : Q ≤ 2^k) (hf : BoundedTape (Q*N) w f)
    (hg : BoundedTape (Q*N) w g) : BoundedTape (Q*N) (2*k+2*w) (inter Q N f g) := by
  intro i hi
  have pos := Nat.pos_of_mul_pos_left (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  let j : Fin N := ⟨i%N,Nat.mod_lt _ pos⟩
  let a : Fin Q := ⟨i/N,(Nat.div_lt_iff_lt_mul pos).mpr hi⟩
  have eq : i = a.val*N+j.val := by
    rw [Nat.mul_comm a.val N]
    exact (Nat.div_add_mod i N).symm
  have row (b : Fin Q) : j.val*Q+b.val < Q*N := by
    rw [Nat.mul_comm Q N]
    exact column_lt j b.isLt
  rw [eq,inter_get f g j.isLt a]
  exact conv_bound fits (fun b => hf _ (row b)) (fun b => hg _ (row b)) a

theorem inter_rotated_bound (F : Factor p q s r) (fits : Q ≤ 2^k)
    (hf : BoundedTape (Q*p^n) w f) (hg : BoundedTape (Q*q^n) w g) :
    BoundedTape (Q*r^n) (2*k+2*(2*F.widthConstant*n+w))
      (inter Q (r^n) (rotateAll F.left n Q f) (rotateAll F.right n Q g)) := by
  obtain ⟨hp,hq,_,_,hx,hy,_⟩ := F.widthConstant_spec
  exact inter_bound fits (rotateAll_bound F.left f n Q hp hx hf)
    (rotateAll_bound F.right g n Q hq hy hg)

theorem inter_value (F : Factor p q s r) (f g : Nat → Int)
    (z : Word s n) (i : Fin Q) :
    rotateAll F.out n Q (inter Q (r^n) (rotateAll F.left n Q f) (rotateAll F.right n Q g))
        ((index z).val*Q+i.val) =
      F.ringContract (fun x a => f (a.val*p^n+(index x).val))
        (fun y b => g (b.val*q^n+(index y).val)) z i := by
  rw [rotateAll_eq _ _ z i.isLt,Factor.ringContract]
  apply congrArg (fun h : Word r n → Int => act F.out h z)
  funext a
  rw [inter_get _ _ (index a).isLt i]
  congr 1
  · funext b
    rw [rotateAll_eq _ _ a b.isLt]
  · funext b
    rw [rotateAll_eq _ _ a b.isLt]

end MSSC.RAM.Flow.RingK
