import MSSC.DocketSeries
import MSSC.DocketCharge

/-! Word bounds for a complete description, including all data streams
and every address in the relocated directory. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle Kron FuseK DonorK GridK MosaicK

variable {n u v b c s r K J w digit H W x : Nat}
    (P : Batch n u v b c s w K) (Z : Engine u v b c s r K J w digit)
    (dest : Part n → Nat) (i : Nat)

private theorem pairs_fit {α : Type} {xs : List α} {f : α → Nat × Nat}
    (fit : ∀ e ∈ xs, Data W ((f e).1 : Int) ∧ Data W ((f e).2 : Int)) :
    ∀ a ∈ SweepK.pairs (xs.map f), Data W (a : Int) := by
  intro a ha
  obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp ha
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact (fit e he).1
  · exact (fit e he).2

theorem shared_fit (sep : 135*2^n ≤ x) (last : Addr H W x)
    (capL : Data W ↑(((u*v)^K*2^w)^(P.m/K+1) : Nat))
    (capR : Data W ↑((b^K*2^w)^(P.m/K+1) : Nat)) :
    ∀ a ∈ shared P Z, Data W (a : Int) := by
  intro a ha
  rw [shared,List.mem_append,List.mem_append] at ha
  rcases ha with tail | mid | right
  · exact pairs_fit (tail_fit P Z sep last capL) a tail
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at mid
    exact (last.down (j:=a) (by omega)).data
  · exact pairs_fit (rightOffsets_fit P Z sep last capR) a right

theorem varying_fit (sep : 135*2^n ≤ x) (last : Addr H W x)
    (width : ∀ p ∈ P.parts, 2*n+2*(p.maps i).bits+7 ≤ W)
    (dst : ∀ p ∈ P.parts, dest p ≤ x)
    (capL : Data W ↑(((u*v)^K*2^w)^(P.m/K+1) : Nat))
    (capC : Data W ↑((c^K*2^w)^(P.m/K+1) : Nat)) :
    ∀ a ∈ varying P Z dest i, Data W (a : Int) := by
  intro a ha
  rcases List.mem_append.mp ha with head | recs
  · exact pairs_fit (left_fit P Z sep last capL) a head
  · exact records_fit P Z dest i sep last width dst capC a recs

theorem header_fit {a t z : Nat} (sa : a+(varying P Z dest i).length ≤ x)
    (st : t+(shared P Z).length ≤ x) (out : x ≤ z) (far : Addr H W (height P z))
    (power : Data W ↑(P.m/K+1 : Nat)) :
    ∀ j ∈ DocketK.header (move P a t z), Data W (j : Int) := by
  intro j hj
  rw [varying_length] at sa
  rw [shared_length] at st
  have num_eq : num (move P a t z) = num P := rfl
  rw [DocketK.header,num_eq] at hj
  simp only [move,List.mem_cons,List.not_mem_nil,or_false] at hj
  by_cases hp : j = P.m/K+1
  · exact hp.symm ▸ power
  · exact (far.down (j:=j) (by unfold height; omega)).data

private theorem realizable (a : Nat) (xs : List Nat) : ∃ m, QuotaK.Tape m a xs := by
  induction xs generalizing a with
  | nil => exact ⟨fun _ => 0,trivial⟩
  | cons x xs ih =>
    obtain ⟨m,tape⟩ := ih (a+1)
    exact ⟨write m a x,write_same ..,QuotaK.tape_congr tape
      (fun j hj _ => by simp [write,show j ≠ a by omega])⟩

variable (z base : Nat) (gs : List (Section n u v b c s w K))

theorem file_fit (nonempty : ∀ g ∈ gs, g.2 ≠ [])
    (common : ∀ g ∈ gs, ∀ P ∈ g.2, shared P Z = g.1)
    (sep : 135*2^n ≤ x) (out : x ≤ z) (last : Addr H W x)
    (high : base+(file Z dest i z base gs).length ≤ x-10)
    (far : ∀ P ∈ gs.flatMap Prod.snd, Addr H W (height P z))
    (power : ∀ P ∈ gs.flatMap Prod.snd, Data W ↑(P.m/K+1 : Nat))
    (width : ∀ P ∈ gs.flatMap Prod.snd, ∀ p ∈ P.parts, 2*n+2*(p.maps i).bits+7 ≤ W)
    (dst : ∀ P ∈ gs.flatMap Prod.snd, ∀ p ∈ P.parts, dest p ≤ x)
    (capL : ∀ P ∈ gs.flatMap Prod.snd, Data W ↑(((u*v)^K*2^w)^(P.m/K+1) : Nat))
    (capR : ∀ P ∈ gs.flatMap Prod.snd, Data W ↑((b^K*2^w)^(P.m/K+1) : Nat))
    (capC : ∀ P ∈ gs.flatMap Prod.snd, Data W ↑((c^K*2^w)^(P.m/K+1) : Nat)) :
    ∀ a ∈ file Z dest i z base gs, Data W (a : Int) := by
  intro a ha
  rcases List.mem_append.mp ha with data | book
  · obtain ⟨g,hg,hm⟩ := List.mem_flatMap.mp data
    rcases List.mem_append.mp hm with first | rest
    · obtain ⟨P,hP⟩ := List.exists_mem_of_ne_nil _ (nonempty g hg)
      have hp : P ∈ gs.flatMap Prod.snd := List.mem_flatMap.mpr ⟨g,hg,hP⟩
      rw [←common g hg P hP] at first
      exact shared_fit P Z sep last (capL P hp) (capR P hp) a first
    · obtain ⟨P,hP,mem⟩ := List.mem_flatMap.mp rest
      have hp : P ∈ gs.flatMap Prod.snd := List.mem_flatMap.mpr ⟨g,hg,hP⟩
      exact varying_fit P Z dest i sep last (width P hp) (dst P hp) (capL P hp) (capC P hp) a mem
  · rcases List.mem_append.mp book with pad | task
    · have eq := (List.mem_replicate.mp pad).2
      exact (last.down (j:=a) (by omega)).data
    · obtain ⟨A,hA,mem⟩ := List.mem_flatMap.mp task
      obtain ⟨m,tape⟩ := realizable base (streams Z dest i gs)
      obtain ⟨P,hp,t,k,rfl,_,mid,hi,_,_⟩ :=
        locate_pair Z dest i z base gs common tape (List.mem_reverse.mp hA)
      rw [file_length] at high
      exact header_fit P Z dest i (a:=k) (t:=t) (by omega) (by omega)
        out (far P hp) (power P hp) a mem

end MSSC.RAM.Flow.DocketK
