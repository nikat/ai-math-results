import MSSC.ArchivePlace
import MSSC.ArchiveBasis
import MSSC.ArchiveRead

/-! Each split descriptor contains the moving headers and the genuine
capacity before the root, and the encoded slices after the root. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK BundleK MountK

variable {n J d cut floor b x : Nat} {ps : List (Part n)} {A : MountK.Plan n} {v : Mem}

def desc (A : MountK.Plan n) (G : Part n → Nat) (J : Nat) (p : Part n) :=
  words (A.setup p J+4)
    (headers p J (basisPtr p (G p)) (A.work p) ++ [p.plan.capacity p.field * p.keys.length]) ++
  words (A.root p+1) (ShiftK.dataWords p.plan)

variable (geo : Place A ps J d cut floor b x) (G : Part n → Nat)
include geo

theorem Place.desc_span {p : Part n} (hp : p ∈ ps) {l : Nat}
    (mem : l ∈ (desc A G J p).map Prod.fst) :
    A.pt p ≤ l ∧ l < KeyK.within p.plan (A.root p) := by
  have low := geo.low p hp
  have room := geo.room p hp
  have mid := geo.mid p hp
  have pos := Nat.two_pow_pos n
  rw [desc,List.map_append,List.mem_append,words_mem,words_mem,List.length_append,
    headers_length,List.length_cons,List.length_nil,ShiftK.dataWords_length] at mem
  rw [KeyK.within_eq]
  unfold Plan.setup offset at *
  omega

theorem Place.desc_nd : ((ps.flatMap (desc A G J)).map Prod.fst).Nodup := by
  rw [List.map_flatMap]
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro p hp
    rw [desc,List.map_append]
    refine List.nodup_append.mpr ⟨words_nodup ..,words_nodup ..,?_⟩
    intro l hl k hk
    have low := geo.low p hp
    rw [words_mem,List.length_append,headers_length,List.length_cons,List.length_nil] at hl
    rw [words_mem] at hk
    unfold Plan.setup offset at *
    omega
  · apply geo.order.imp_of_mem
    intro p q hp hq sep l hl k hk
    have left := geo.desc_span G hp hl
    have right := geo.desc_span G hq hk
    omega

theorem Place.desc_range {e : Nat × Nat} (he : e ∈ ps.flatMap (desc A G J)) :
    cut ≤ e.1 ∧ e.1 < floor := by
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp he
  have span := geo.desc_span G hp (List.mem_map_of_mem mem)
  exact ⟨Nat.le_trans (geo.index p hp) span.1,Nat.lt_of_lt_of_le span.2 (geo.high p hp)⟩

theorem Place.desc_spec (hv : ∀ e ∈ ps.flatMap (desc A G J), v e.1 = e.2)
    (p : Part n) (hp : p ∈ ps) (β k : Nat) (f g h : Table n) :
    v (A.root p-6) = ↑(p.plan.capacity p.field * p.keys.length : Nat) ∧
    ∀ i < J, QuotaK.Tape v (A.root p+1) (ShiftK.dataWords (p.stage i)) ∧
      params v (A.root p) (J-1-i) (basisPtr p (G p) i) (p.maps i).bits (A.work p)
        (p.pool β k f g h i).cap := by
  have read (e) (he : e ∈ desc A G J p) := hv e (List.mem_flatMap.mpr ⟨p,hp,he⟩)
  have front : QuotaK.Tape v (A.setup p J+4)
      (headers p J (basisPtr p (G p)) (A.work p) ++ [p.plan.capacity p.field * p.keys.length]) :=
    words_tape _ _ v (fun e he => read e (List.mem_append_left _ he))
  have source : QuotaK.Tape v (A.root p+1) (ShiftK.dataWords p.plan) :=
    words_tape _ _ v (fun e he => read e (List.mem_append_right _ he))
  rw [ShiftK.tape_append_iff,headers_length] at front
  have lo := geo.low p hp
  constructor
  · rw [show A.root p-6 = A.setup p J+4+4*J by unfold Plan.setup offset at *; omega]
    exact front.2.1
  · intro i hi
    refine ⟨source,headers_tape p J _ _ β k f g h ?_ ?_ i hi⟩
    · unfold offset at *
      omega
    · rw [show A.root p-offset (J-1)-3 = A.setup p J+4 by unfold Plan.setup offset at *; omega]
      exact front.1

end MSSC.RAM.Flow.ArchiveK
