import MSSC.DocketSections

/-! A complete directory image for many right prefixes. No input,
target value or trial modulus is used to compute this image. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle Kron FuseK DonorK GridK MosaicK

variable {n u v b c s r K J w digit : Nat}
    (Z : Engine u v b c s r K J w digit) (dest : Part n → Nat) (i : Nat)
    (z base : Nat) (gs : List (Section n u v b c s w K))


def dir := base+(streams Z dest i gs).length

def file := streams Z dest i gs ++ directory (arrange Z dest i z base gs) DocketK.header

theorem file_length :
    (file Z dest i z base gs).length =
      (streams Z dest i gs).length+13*((gs.flatMap Prod.snd).length+1) := by
  rw [file,List.length_append,directory_length _ _ (fun _ _ => rfl),arrange_length]

variable {H W x : Nat} {R : Nat → Prop} {st : Mem}

structure Stored (H W x : Nat) (R : Nat → Prop) (st : Mem) : Prop where
  common : ∀ g ∈ gs, ∀ P ∈ g.2, shared P Z = g.1
  sep : 135*2^n ≤ x
  out : x ≤ z
  far : ∀ P ∈ gs.flatMap Prod.snd, Addr H W (height P z)
  power : ∀ P ∈ gs.flatMap Prod.snd, Data W ↑(P.m/K+1 : Nat)
  low : 80 ≤ base
  high : base+(file Z dest i z base gs).length ≤ x-10
  ptr : st (x-10) = dir Z dest i base gs
  tape : QuotaK.Tape st base (file Z dest i z base gs)
  stable : ∀ j, j = x-10 ∨ (base ≤ j ∧ j < base+(file Z dest i z base gs).length) ∨
    (132*2^n ≤ j ∧ j < 134*2^n) ∨ j = 32 ∨ (40 ≤ j ∧ j ≤ 42) → BundleK.fixed R j

namespace Stored

variable {Z dest i z base gs}

theorem assigned (d : Stored Z dest i z base gs H W x R st)
    {A : Batch n u v b c s w K} {rest : List (Batch n u v b c s w K)}
    (suf : (A::rest) <:+ arrange Z dest i z base gs) :
    ∃ P ∈ gs.flatMap Prod.snd, ∃ o a, A = move P a o z ∧ base ≤ a ∧
      Filed P Z dest i a o z H W x (dir Z dest i base gs) (rest.length+1) R st := by
  have tape := d.tape
  rw [file,ShiftK.tape_append_iff] at tape
  obtain ⟨P,mem,o,a,eq,lo,mid,hi,commonTape,recTape⟩ :=
    locate_pair Z dest i z base gs d.common tape.1 (suf.subset List.mem_cons_self)
  have hd : QuotaK.Tape st (dir Z dest i base gs+13*(rest.length+1)) (DocketK.header A) :=
    directory_tape _ _ (fun _ _ => rfl) tape.2 suf
  rw [eq] at hd
  have len := suf.length_le
  rw [List.length_cons,arrange_length] at len
  have bound := d.high
  rw [file_length] at bound
  have low := d.low
  refine ⟨P,mem,o,a,eq,by omega,by omega,by omega,?_,by omega,by omega,?_,d.sep,d.out,d.far P mem,
    d.power P mem,d.ptr,hd,recTape,commonTape,?_⟩
  · unfold dir; omega
  · unfold dir; omega
  · intro j hj
    apply d.stable
    rw [file_length]
    unfold dir at hj
    omega

end Stored
end MSSC.RAM.Flow.DocketK
