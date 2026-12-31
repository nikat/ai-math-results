import MSSC.LetterInput
import MSSC.LetterOutput

/-! A concrete mixed tensor. The mask lookup shared across splits
uses a local address and the split encoded in the output letter. -/
namespace MSSC.RAM.Flow.LetterK
open Covering DonorK Kron MosaicK GridK

variable {n m s r d w : Nat}

structure Spec (s r : Nat) where
  R : Nat
  t : Nat
  h : Nat
  need : Nat
  q : Nat
  x : Nat
  y : Nat
  field : Fin r → Fin s → Bool
  action : Mask.Addr t → Fin r → Fin s → Bool
  uniform : ∀ i, OrbitK.wt (field i) = h
  rows : 0 < R
  splits : 0 < r
  fit : q ≤ h
  fst : x ≤ s
  snd : y ≤ s

namespace Spec

variable (L : Spec s r)

def xs := slice L.x (fun _ => true : Fin s → Bool)
def ys := slice L.y (fun _ => true : Fin s → Bool)
def zs := choices L.field L.q

theorem xs_pos : 0 < L.xs.length := by
  rw [xs,slice_all,Quota.ways_pos]
  exact L.fst

theorem ys_pos : 0 < L.ys.length := by
  rw [ys,slice_all,Quota.ways_pos]
  exact L.snd

theorem zs_pos : 0 < L.zs.length := by
  rw [zs,choices_length _ _ L.h L.uniform]
  exact Nat.mul_pos L.splits (Nat.mul_pos ((Quota.ways_pos _ _).mpr L.fit) (Nat.two_pow_pos _))

def out (z : Fin (L.R*L.zs.length)) : LocalC s r :=
  let c := L.zs[rightFin z]
  ⟨(leftFin z).val,c.1,L.field c.1,bitsOf c.2.2,bitsOf c.2.1,L.need⟩

def T : LocalTensor (L.R*2^L.t*L.xs.length) L.ys.length (L.R*L.zs.length) s r :=
  ⟨left L.R L.t L.action L.xs, right L.ys, L.out⟩

def emit (digit : Fin L.R) (i : Fin r) (J P : Index s) :=
  pairFin digit (lookup L.zs L.zs_pos (i,J,P))

theorem emit_eq (digit : Fin L.R) (i : Fin r) (J P : Index s) (mem : (i,J,P) ∈ L.zs) :
    L.T.C (L.emit digit i J P) =
      ⟨digit.val,i,L.field i,bitsOf P,bitsOf J,L.need⟩ := by
  simp only [T,out,emit,leftFin_pairFin,rightFin_pairFin,lookup_get L.zs L.zs_pos _ mem]

theorem dimensions :
    L.R*2^L.t*L.xs.length = L.R*2^L.t*Quota.ways s L.x ∧
    L.ys.length = Quota.ways s L.y ∧
    L.R*L.zs.length = L.R*(r*(Quota.ways L.h L.q * 2^(L.h-L.q))) := by
  rw [xs,ys,zs,slice_all,slice_all,choices_length _ _ L.h L.uniform]
  exact ⟨rfl,rfl,rfl⟩

end Spec
end MSSC.RAM.Flow.LetterK
