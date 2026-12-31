import MSSC.DocketReady
import MSSC.DocketSpace
import MSSC.DocketExtent
import MSSC.DocketWords

/-! The complete image fits given three power bounds, the widest
mask length in the family and space for the two expanded lists. -/
namespace MSSC.RAM.Flow.PanelK.Design.Series
open Covering Covering.Bundle DonorK Kron LetterK MosaicK DocketK

variable {n m s r w i K J digit quota : Nat} {L : Spec s r} {p : Part n}
    {U : Design n m (m/K+1) w L} {S : U.Split p i}
    (Y : Series S quota)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K J w digit)
    (dest : Part n → Nat) (z base : Nat)

variable {x H W : Nat}

def limit (U : Design n m (m/K+1) w L) (p : Part n) (i z : Nat) :=
  z+3*((2^(p.stage i).D.bits*L.R^m)*
    (Quota.ways (coords U.loc).length U.A*(Quota.ways s L.x)^m))+
    3*(Quota.ways (coords U.loc).length U.B*(Quota.ways s L.y)^m)

structure Bounds (H W x : Nat) : Prop where
  sep : 135*2^n ≤ base
  room : base+(Y.cells Z dest z base).length ≤ x-10
  out : x ≤ z
  far : Addr H W (limit U p i z)
  power : Data W ↑(m/K+1 : Nat)
  width : ∀ q ∈ Y.parts, 2*n+2*(q.maps i).bits+7 ≤ W
  slots : ∀ q ∈ Y.parts, dest q < base
  capL : Data W ↑(((L.R*2^L.t*L.xs.length)^K*2^w)^(m/K+1) : Nat)
  capR : Data W ↑((L.ys.length^K*2^w)^(m/K+1) : Nat)
  capC : Data W ↑(((L.R*L.zs.length)^K*2^w)^(m/K+1) : Nat)

theorem uniform {P} (mem : P ∈ (Y.sections Z).flatMap Prod.snd) :
    P.parts = Y.parts ∧ P.m = m := by
  rw [merge,allTasks,List.mem_flatMap] at mem
  obtain ⟨_,_,hB⟩ := mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hB
  exact ⟨rfl,rfl⟩

variable {Y Z dest z base}

theorem Bounds.last (b : Y.Bounds Z dest z base H W x) : Addr H W x :=
  b.far.down (by have := b.out; unfold limit; omega)

theorem Bounds.words (b : Y.Bounds Z dest z base H W x) :
    ∀ a ∈ Y.cells Z dest z base, Data W (a : Int) := by
  have high := b.room
  have lo := b.sep
  have := Nat.two_pow_pos n
  refine file_fit Z dest i z base (Y.sections Z) (Y.section_nonempty Z) (Y.sections_common Z)
    (by omega) b.out b.last high ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [Y.merge]; exact Y.far b.far
  · intro P hP; rw [(Y.uniform Z hP).2]; exact b.power
  · intro P hP; rw [(Y.uniform Z hP).1]; exact b.width
  · intro P hP
    rw [(Y.uniform Z hP).1]
    intro q hq
    have := b.slots q hq
    omega
  · intro P hP; rw [(Y.uniform Z hP).2]; exact b.capL
  · intro P hP; rw [(Y.uniform Z hP).2]; exact b.capR
  · intro P hP; rw [(Y.uniform Z hP).2]; exact b.capC

theorem Bounds.stored {st : Mem} {R : Nat → Prop} (b : Y.Bounds Z dest z base H W x)
    (ptr : st (x-10) = Y.location Z dest base)
    (tape : QuotaK.Tape st base (Y.cells Z dest z base))
    (axes : ∀ j, BundleK.axisKept n j → BundleK.fixed R j)
    (keep : ∀ j, base ≤ j → j < x-9 → BundleK.fixed R j) :
    DocketK.Stored Z dest i z base (Y.sections Z) H W x R st := by
  have high := b.room
  have low := b.sep
  have := Nat.two_pow_pos n
  refine ⟨Y.sections_common Z,by omega,b.out,?_,?_,by omega,high,ptr,tape,?_⟩
  · rw [Y.merge]; exact Y.far b.far
  · intro P hP; rw [(Y.uniform Z hP).2]; exact b.power
  · intro j hj
    change j = x-10 ∨ (base ≤ j ∧ j < base+(Y.cells Z dest z base).length) ∨ _ at hj
    by_cases mid : base ≤ j ∧ j < x-9
    · exact keep j mid.1 mid.2
    apply axes
    unfold BundleK.axisKept
    omega

end MSSC.RAM.Flow.PanelK.Design.Series
