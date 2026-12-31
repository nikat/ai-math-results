import MSSC.ArchivePlace

/-! The common archive protects the source words of every split.
Writing the moving packets and the stage image avoids those words. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK BundleK MountK

variable {n i B J d cut floor x b count base l : Nat} {p : Part n}
    {ps : List (Part n)} {A : MountK.Plan n} {xs : List Nat}
    (g : Place A ps J d cut floor b x)

include g

private theorem Place.bounds (hl : keep A ps J d cut b x l) :
    (axisKept n l ∨ l = 49 ∨ 80 ≤ l) ∧
    (l ≤ d-3 ∨ d ≤ l ∧ l < cut ∨
      (cut ≤ l ∧ l < floor ∧ ∃ q ∈ ps, localRead A J q l) ∨ b ≤ l) := by
  have start := g.start
  have lo := g.lo
  have first := g.first
  have mid := g.before
  have next := g.next
  rcases hl with axis | rfl | control | globals | ⟨q,hq,pos⟩ | tail
  · refine ⟨.inl axis,.inl ?_⟩
    unfold axisKept at axis
    omega
  · exact ⟨.inr (.inl rfl),.inl (by omega)⟩
  · exact ⟨.inr (.inr (by omega)),.inl control.2⟩
  · exact ⟨.inr (.inr (by omega)),.inr (.inl globals)⟩
  · have r := g.range hq pos
    have a := g.index q hq
    have c := g.high q hq
    exact ⟨.inr (.inr (by omega)),.inr (.inr (.inl ⟨by omega,by omega,q,hq,pos⟩))⟩
  · exact ⟨.inr (.inr (by omega)),.inr (.inr (.inr tail.1))⟩

private theorem Place.position (hp : p ∈ ps) (hl : keep A ps J d cut b x l) :
    l < A.pt p ∨ localRead A J p l ∨ KeyK.within p.plan (A.root p) ≤ l := by
  have first := g.first
  have low := g.index p hp
  have top := g.high p hp
  have stop := g.next
  rcases (g.bounds hl).2 with pre | early | ⟨_,_,q,hq,read⟩ | late
  · exact .inl (by omega)
  · exact .inl (by omega)
  · have pos := g.range hq read
    rcases g.sep.order hp hq with rfl | before | after
    · exact .inr (.inl read)
    · exact .inr (.inr (Nat.le_trans before pos.1))
    · exact .inl (Nat.lt_of_lt_of_le pos.2 after)
  · exact .inr (.inr (by omega))

theorem Place.safeR :
    ∀ p ∈ ps, ∀ l, fixed (region A ps J d cut b x) l →
      Exact.stable (familyRegion p.plan (A.work p) (A.root p) (J+1)) l := by
  rintro p hp l ⟨⟨hl,scan⟩,neq⟩
  have reg := (g.bounds hl).1
  unfold axisKept at reg
  have pos := g.position hp hl
  have room := g.room p hp
  have mid := g.mid p hp
  have low := g.low p hp
  unfold localRead at pos
  unfold Plan.setup at pos mid
  have whereAt : l < A.work p ∨ A.root p-offset J-3 ≤ l := by
    rw [KeyK.within_eq] at pos
    omega
  refine ⟨⟨⟨?_,?_⟩,whereAt,by omega,by omega,by omega,by omega⟩,scan⟩
  · unfold KeyK.kept QuotaK.retained
    omega
  · unfold offset at mid low
    omega

theorem Place.protect (hp : p ∈ ps)
    (gap : A.work p + 2^(p.maps i).bits ≤ A.setup p J) :
    ∀ l, fixed (region A ps J d cut b x) l →
      ShiftK.saved (p.stage i) (A.work p) (A.root p) l ∧ l ≠ 55 := by
  intro l hl
  obtain ⟨⟨stable,loc,_,_,_,away⟩,_⟩ := g.safeR p hp l hl
  exact ⟨⟨stable,loc.imp_right (Nat.le_trans gap)⟩,by omega⟩

theorem Place.away (site : ∀ p ∈ ps, A.Site p i J B base)
    (le : floor ≤ base) (high : base+xs.length ≤ b) :
    ∀ e ∈ A.state ps i J B d x count base xs, ¬ region A ps J d cut b x e.1 := by
  rintro e he ⟨hl,_⟩
  have pos := (g.bounds hl).2
  have lo := g.lo
  have first := g.first
  have before := g.before
  have mem := List.mem_map.mpr ⟨e,he,(rfl : e.1 = e.1)⟩
  rw [Plan.state,List.map_append,List.map_append,List.mem_append,List.mem_append] at mem
  rcases mem with control | table | data
  · simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at control
    omega
  · rw [Plan.table,List.map_flatMap] at table
    obtain ⟨q,hq,h⟩ := List.mem_flatMap.mp table
    have bounds := (site q hq).writes_range h
    rcases g.position hq hl with early | read | late
    · exact Nat.not_lt.mpr bounds.1 early
    · rw [Plan.writes,List.map_cons,List.mem_cons,Plan.fields,List.map_append,List.mem_append,
        Plan.heads,Plan.packet,words_mem,words_mem,header_length,CollectK.blank_length] at h
      change e.1 = A.root q+2 ∨ _ at h
      have edge := (site q hq).packet_end
      have valid := (site q hq).valid
      unfold localRead at read
      unfold Plan.setup at h read edge
      omega
    · rw [KeyK.within_eq] at late
      omega
  · rw [words_mem] at data
    omega

end MSSC.RAM.Flow.ArchiveK
