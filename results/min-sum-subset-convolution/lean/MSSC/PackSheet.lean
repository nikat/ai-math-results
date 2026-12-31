import MSSC.PackSplitIndex

/-! The static data of a letter with a common mask in the relative
coordinates of each split. No membership witness is stored in an
address or supplied as part of a signed input. -/
namespace MSSC.Edition2.Block
open Mask Covering RAM.Flow RAM.Flow.LetterK RAM.Flow.Butterfly Masks

structure Sheet (m d r : Nat) where
  L : Spec (m+d) r
  order : Fin r → Masks.Order (m+d)
  shift : Addr L.t → Nat
  bound : ∀ a, shift a < 2^m
  field : ∀ i k, L.field i k = decide ((order i).pos k.val < m)
  action : ∀ a i k, L.action a i k = bit (shift a) ((order i).pos k.val)
  lin : ∀ i, LinearMask (fun a => L.action a i)

variable {m d r : Nat}

theorem cover_position (Z X : List Tint) (i : Fin (splitCover [Z,X]).length)
    (k : Fin (Z.length+X.length)) :
    coverField Z X i k = decide (((splitCover [Z,X]).get i).idxOf k.val < Z.length) := by
  let a := (splitCover [Z,X]).get i
  have nd := (cover_order Z X i).nodup_iff.mp List.nodup_range
  have mem := (cover_order Z X i).mem_iff.mp (List.mem_range.mpr k.isLt)
  have inside : a.idxOf k.val < a.length := List.idxOf_lt_length_iff.mpr mem
  suffices h : k.val ∈ a.take Z.length ↔ a.idxOf k.val < Z.length by
    simp only [coverField,h,a]
  constructor
  · intro yes
    obtain ⟨j,hj,h⟩ := List.mem_iff_getElem.mp yes
    rw [List.length_take] at hj
    rw [List.getElem_take] at h
    rw [← nd.getElem_inj.mp (h.trans (List.getElem_idxOf inside).symm)]
    exact (Nat.lt_min.mp hj).1
  · intro yes
    exact List.mem_iff_getElem.mpr ⟨_,by rw [List.length_take]; exact Nat.lt_min.mpr ⟨yes,inside⟩,
      by rw [List.getElem_take,List.getElem_idxOf inside]⟩

def cover (z : Binary.Zone) (t : Nat) (Z X : List Tint) (b : Nat) (h : Z.length=z.n) :
    Sheet Z.length X.length (splitCover [Z,X]).length where
  L := z.spec t Z X b
  order i := ⟨_,cover_order Z X i⟩
  shift a := offset (z.localMap t a)
  bound a := by rw [h];exact offset_lt _
  field := cover_position Z X
  action := fun _ _ _ => rfl
  lin := z.linear t Z X

namespace Sheet

variable (p : Sheet m d r)

abbrev A := p.L.R*2^p.L.t*p.L.xs.length
abbrev B := p.L.ys.length
abbrev C := p.L.R*p.L.zs.length

def x (i : Fin p.L.R) (a : Addr p.L.t) (k : Fin p.L.xs.length) : Fin p.A :=
  Kron.pairFin (Kron.pairFin i (address p.L.t a)) k
def y (k : Fin p.L.ys.length) : Fin p.B := k
def wholeX (k : Fin p.L.xs.length) := p.L.xs.get k
def wholeY (k : Fin p.L.ys.length) := p.L.ys.get k

theorem x_spec (i : Fin p.L.R) (a : Addr p.L.t) (k : Fin p.L.xs.length) :
    p.L.T.A (p.x i a k) = ⟨i.val,p.L.action a,bitsOf (p.wholeX k)⟩ := by
  simp only [Spec.T,x,left,Kron.leftFin_pairFin,Kron.rightFin_pairFin,decode_address]
  rfl

theorem y_spec (k : Fin p.L.ys.length) :
    p.L.T.B (p.y k) = ⟨bitsOf (p.wholeY k)⟩ := rfl

theorem stationary (a : Addr p.L.t) (i : Fin r) (k : Fin (m+d))
    (out : p.L.field i k = false) : p.L.action a i k = false := by
  rw [p.field,decide_eq_false_iff_not] at out
  rw [p.action]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (p.bound _)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt out)))

end Sheet
end MSSC.Edition2.Block
