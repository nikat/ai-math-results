import MSSC.DocketMove
import MSSC.DocketFit
import MSSC.DocketRead
import MSSC.DocketBook

/-! The two resident streams and the directory sit below the tensor
workspace. The expanded left and right inputs occupy adjacent ranges. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle Kron FuseK DonorK GridK MosaicK

variable {n u v b c s r K J w digit : Nat}
    (P : Batch n u v b c s w K) (Z : Engine u v b c s r K J w digit)
    (dest : Part n → Nat) (i : Nat)

variable {a t z H W x dir rem : Nat} {R : Nat → Prop} {st : Mem}

def height (z : Nat) := z+3*(P.C.parts.heads.length*P.C.parts.tails.length)+3*P.C.parts.right.length

structure Filed (a t z H W x dir rem : Nat) (R : Nat → Prop) (st : Mem) : Prop where
  la : 80 ≤ a
  lt : 80 ≤ t
  ld : 80 ≤ dir
  sa : a+(varying P Z dest i).length ≤ x-10
  stp : t+(shared P Z).length ≤ x-10
  sd : dir+13*rem+13 ≤ x-10
  sep : 135*2^n ≤ x
  out : x ≤ z
  far : Addr H W (height P z)
  power : Data W ↑(P.m/K+1 : Nat)
  ptr : st (x-10) = dir
  book : QuotaK.Tape st (dir+13*rem) (DocketK.header (move P a t z))
  recs : QuotaK.Tape st a (varying P Z dest i)
  lists : QuotaK.Tape st t (shared P Z)
  stable : ∀ j, j = x-10 ∨ (dir+13*rem ≤ j ∧ j < dir+13*rem+13) ∨
    (a ≤ j ∧ j < a+(varying P Z dest i).length) ∨
    (t ≤ j ∧ j < t+(shared P Z).length) ∨
    (132*2^n ≤ j ∧ j < 134*2^n) ∨ j = 32 ∨ (40 ≤ j ∧ j ≤ 42) → BundleK.fixed R j

namespace Filed

variable {P Z dest i} (d : Filed P Z dest i a t z H W x dir rem R st)

include d

theorem last : Addr H W x :=
  d.far.down (by have := d.out; unfold height; omega)

theorem left (cap : Data W ↑(((u*v)^K*2^w)^(P.m/K+1) : Nat)) :
    Tables P.C.parts.heads P.C.parts.tails (P.C.leftOffsets Z.hk Z.a₀)
      (P.C.tailOffsets Z.hk Z.a₀) H W x a t z st := by
  have sa := d.sa
  have sb := d.stp
  rw [varying_length] at sa
  rw [shared_length] at sb
  exact ⟨d.la,d.lt,by omega,by omega,d.out,d.far.down (Nat.le_add_right ..),
    (head_tape P Z dest i a d.recs).1,(shared_tape P Z t d.lists).1,
    left_fit P Z d.sep d.last cap⟩

theorem right :
    Tables [()] P.C.parts.right (fun _ => (0,133*2^n))
      (rightOffsets Z.hk Z.b₀ P.C.second P.C.loc) H W x (move P a t z).a₂ (move P a t z).b₂
        (move P a t z).z₂ st := by
  obtain ⟨_,base,ys⟩ := shared_tape P Z t d.lists
  have sb := d.stp
  rw [shared_length] at sb
  have lo := d.lt
  have xz := d.out
  refine ⟨?_,?_,?_,?_,?_,?_,base,ys,right_fit n d.sep d.last⟩
  all_goals simp only [move,List.length_cons,List.length_nil]
  all_goals try omega
  change Addr H W (_+3*(1*P.C.parts.right.length))
  rw [Nat.one_mul]
  exact d.far

theorem place (β k : Nat) (f g h : Table n) (V : Nat) :
    let A := move P a t z
    Place H W x dir rem A.startAt (A.m/K+1) R st (A.G Z st) (A.F Z st)
      (A.jobs Z dest β k f g h i V) := by
  dsimp only
  have sa := d.sa
  have sd := d.sd
  have start := d.la
  have low := d.ld
  rw [varying_length] at sa
  rw [jobs_move]
  refine ⟨by omega,d.last,d.ptr,low,by omega,?_,?_,?_,?_,?_,d.power,?_⟩
  · rw [jobs_length]
    exact (header_eq (move P a t z) Z st) ▸ d.book
  · simp only [Grid.stop,Batch.G,Batch.F,expand,List.length_map,move,Nat.le_refl]
  · rw [jobs_tape]
    exact (head_tape P Z dest i a d.recs).2
  · change 80 ≤ a+2*P.C.parts.heads.length
    omega
  · rw [jobs_length]
    change a+2*P.C.parts.heads.length+4*num P ≤ x-9
    omega
  · intro j hj
    apply d.stable
    rw [jobs_length] at hj
    have := DocketK.reads _ _ _ _ hj
    simp only [move] at this
    rw [varying_length,shared_length]
    omega

end Filed
end MSSC.RAM.Flow.DocketK
