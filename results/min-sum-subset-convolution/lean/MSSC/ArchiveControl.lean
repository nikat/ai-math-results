import MSSC.ArchivePlace

/-! The common control tape carries the three scoring parameters,
the archive pointer and the directory of split descriptors. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK BundleK MountK

variable {n J d cut floor b x l D M C H W : Nat} {ps : List (Part n)}
    {A : MountK.Plan n} {v : Mem}

def controls (ps : List (Part n)) (root : Part n → Nat) (d b D M C : Nat) :=
  (49,d) :: (words (d-6) [C,M,D,b] ++ words d (ps.length :: ps.map root))

variable (geo : Place A ps J d cut floor b x)
include geo

private theorem Place.classify (hl : region A ps J d cut b x l) :
    l < 2 ∨ l = 8 ∨ l = 9 ∨ l = 32 ∨ 40 ≤ l ∧ l ≤ 42 ∨ l = 49 ∨ 80 ≤ l ∧ l < x-9 := by
  have lo := geo.lo
  have idx := geo.first
  have before := geo.before
  have after := geo.next
  have last := geo.last
  rcases hl.1 with ax | reg | ctrl | gens | ⟨p,hp,localRead⟩ | tail
  · have start := geo.start
    have pow := geo.axis
    unfold axisKept at ax
    omega
  · omega
  · omega
  · omega
  · have range := geo.range hp localRead
    have low := geo.index p hp
    have high := geo.high p hp
    omega
  · omega

theorem Place.zone :
    ∀ l, BundleK.fixed (region A ps J d cut b x) l → SweepK.zone (x-9) l := by
  rintro l ⟨hl,ne⟩
  have range := geo.classify hl
  unfold SweepK.zone
  omega

theorem Place.tail (lo : b ≤ l) (hi : l < x-9) :
    BundleK.fixed (region A ps J d cut b x) l := by
  have start := geo.lo
  have idx := geo.first
  have before := geo.before
  have after := geo.next
  exact ⟨⟨.inr (.inr (.inr (.inr (.inr ⟨lo,hi⟩)))),by omega⟩,by omega⟩

theorem Place.control (lo : d-6 ≤ l) (hi : l ≤ d-3) : region A ps J d cut b x l := by
  have start := geo.lo
  exact ⟨.inr (.inr (.inl ⟨lo,hi⟩)),by omega⟩

theorem Place.quiet : Quiet (region A ps J d cut b x) := by
  intro l hl
  have range := geo.classify hl
  omega

theorem Place.regs : SafeRegs (region A ps J d cut b x) := by
  intro l hl
  have range := geo.classify hl
  omega

variable (hv : ∀ e ∈ controls ps A.root d b D M C, v e.1 = e.2)
include hv

private theorem Place.control_words :
    v (d-6) = C ∧ v (d-5) = M ∧ v (d-4) = D ∧ v (d-3) = b := by
  have tape : QuotaK.Tape v (d-6) [C,M,D,b] :=
    words_tape _ _ _ fun e he => hv e (List.mem_cons_of_mem _ (List.mem_append_left _ he))
  obtain ⟨c,m,k,ptr,_⟩ := tape
  have lo := geo.lo
  rw [show d-6+1 = d-5 by omega] at m
  rw [show d-6+1+1 = d-4 by omega] at k
  rw [show d-6+1+1+1 = d-3 by omega] at ptr
  exact ⟨c,m,k,ptr⟩

theorem Place.ctrl_ptr : v (d-3) = b := (geo.control_words hv).2.2.2

theorem Place.fixed : Fixed (region A ps J d cut b x) v d D M C := by
  obtain ⟨c,m,k,_⟩ := geo.control_words hv
  refine ⟨geo.quiet,fun _ hl => hl.2,?_,hv (49,d) List.mem_cons_self,k,m,c⟩
  intro j hj
  rcases hj with rfl | hk
  · exact ⟨.inr (.inl rfl),by decide⟩
  · exact geo.control (by omega) (by omega)

theorem Place.directory (far : Addr H W x) :
    Directory (region A ps J d cut b x) v H W d (ps.map A.root) := by
  have tape : QuotaK.Tape v d (ps.length :: ps.map A.root) :=
    words_tape _ _ _ fun e he => hv e (List.mem_cons_of_mem _ (List.mem_append_right _ he))
  have ctrl := geo.fixed hv
  have idx := geo.first
  have lo := geo.lo
  refine ⟨geo.regs,ctrl.ptr,ctrl.needed _ (.inl rfl),lo,?_,?_,tape.2,far.down ?_⟩
  · intro j hj top
    rw [List.length_map] at top
    exact ⟨.inr (.inr (.inr (.inl ⟨hj,by omega⟩))),by omega⟩
  · rw [List.length_map]
    exact tape.1
  · rw [List.length_map]
    have before := geo.before
    have after := geo.next
    have last := geo.last
    omega

end MSSC.RAM.Flow.ArchiveK
