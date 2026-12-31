import MSSC.LetterTensor
import MSSC.OrbitCore

/-! The requested pivot is masked down to its local field. Even
when the donor is translated, no pivot bit on J can be set. -/
namespace MSSC.RAM.Flow.LetterK
open Covering Covering.Bundle DonorK Kron MosaicK GridK

namespace Spec
variable {n m s r d w t : Nat} (L : Spec s r)


def digit (m : Nat) (pool : List (Index n)) (B : Index n) (j : Fin m) : Fin L.R :=
  ⟨OrbitK.tag L.R m pool B j % L.R,Nat.mod_lt _ L.rows⟩

theorem digit_val (m : Nat) (pool : List (Index n)) (cap : pool.length ≤ L.R^m)
    (B : Index n) (hb : B ∈ pool) (j : Fin m) :
    (L.digit m pool B j).val = OrbitK.tag L.R m pool B j :=
  Nat.mod_eq_of_lt (OrbitK.tag_lt _ _ _ cap _ hb j)

variable (D : MapSpec n) (slot : Fin m → Fin s → Fin n) (split : Fin m → Fin r)
    (l : Join.Label n) (γ : Mask.Addr D.bits) (j : Fin m)

def jb := mask fun k => L.field (split j) k && bitsOf l.2 (slot j k)
def pb := mask fun k => L.field (split j) k && pivotBit D γ l (slot j k)

theorem jb_bits (k : Fin s) :
    bitsOf (L.jb slot split l j) k = (L.field (split j) k && bitsOf l.2 (slot j k)) :=
  mask_bit _ _

theorem pb_bits (k : Fin s) :
    bitsOf (L.pb D slot split l γ j) k =
      (L.field (split j) k && pivotBit D γ l (slot j k)) :=
  mask_bit _ _

variable (p : Part n) (aligned : ∀ k, L.field (split j) k = p.field (slot j k))
    (count : localCount p slot j l.2 = L.q)

include aligned count in
theorem present : (split j,L.jb slot split l j,L.pb D slot split l γ j) ∈ L.zs := by
  rw [zs,mem_choices]
  refine ⟨fun k hk => ?_,?_,fun k hk => ?_⟩
  · rw [jb_bits] at hk
    exact ((Bool.and_eq_true _ _).mp hk).1
  · rw [←count,OrbitK.wt,localCount]
    apply List.countP_congr
    intro k _
    rw [jb_bits,aligned]
  · rw [pb_bits] at hk
    obtain ⟨on,hi⟩ := (Bool.and_eq_true _ _).mp hk
    rw [jb_bits,on,Bool.true_and]
    refine ⟨rfl,?_⟩
    cases h : bitsOf l.2 (slot j k) with
    | false => rfl
    | true => simp [pivotBit,h,Mask.shiftBit] at hi

def request (digit : Fin m → Fin L.R) : Word (L.R*L.zs.length) m :=
  fun a => L.emit (digit a) (split a) (L.jb slot split l a) (L.pb D slot split l γ a)

include aligned count in
theorem request_eq (digit : Fin m → Fin L.R) :
    L.T.C (L.request D slot split l γ digit j) =
      ⟨(digit j).val, split j, L.field (split j),
        bitsOf (L.pb D slot split l γ j), bitsOf (L.jb slot split l j), L.need⟩ :=
  L.emit_eq _ _ _ _ (L.present D slot split l γ j p aligned count)

end Spec
end MSSC.RAM.Flow.LetterK
