import MSSC.ChunkLinked

/-! Width checks for the registers and split-specific words that are
installed once before the first trial. -/
namespace MSSC.RAM.Flow.SpliceK
open Covering Covering.Bundle ArchiveK MountK

variable {n H W J d cut floor b x D M C : Nat} {A : MountK.Plan n}
    {ps : List (Part n)} {G : Part n → Nat}

private theorem capacity_fit (p : Part n) (width : 2*n+2 ≤ W) (whole : p.plan.Whole p.field) :
    Data W (↑(p.plan.capacity p.field*p.keys.length : Nat)) := by
  let z : Table n := fun _ => 0
  rw [←Plan.genuine_cap_eq p 0 0 z z z]
  exact ShiftK.fit width (ScoreK.genuine_cap_whole p.plan p.field p.opened p.maps 0 0 z z z whole)

variable (geo : Place A ps J d cut floor b x) (banks : Banks ps J d cut G)
    (last : Addr H W x)

include geo last in
theorem controls_fit (dd : Data W (D : Int)) (dm : Data W (M : Int)) (dc : Data W (C : Int)) :
    ∀ e ∈ controls ps A.root d b D M C, Data W (e.2 : Int) := by
  have first := geo.first
  have before := geo.before
  have next := geo.next
  have stop := geo.last
  intro e he
  rw [controls,List.mem_cons,List.mem_append] at he
  rcases he with rfl | ctrl | roots
  · exact (last.down (j:=d) (by omega)).data
  · have mem := words_val _ _ ctrl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with eq | eq | eq | eq
    · rw [eq]; exact dc
    · rw [eq]; exact dm
    · rw [eq]; exact dd
    · rw [eq]; exact (last.down (j:=b) (by omega)).data
  · rcases List.mem_cons.mp (words_val _ _ roots) with len | ptr
    · rw [len]; exact (last.down (j:=ps.length) (by omega)).data
    · obtain ⟨p,hp,eq⟩ := List.mem_map.mp ptr
      have high := geo.high p hp
      rw [KeyK.within_eq] at high
      have pow := Nat.two_pow_pos n
      exact (last.down (j:=e.2) (by omega)).data

include geo banks last

theorem desc_fit (p : Part n) (hp : p ∈ ps)
    (bits : ∀ i < J, 2*n+2*(p.maps i).bits+7 ≤ W)
    (capacity : Data W (↑(p.plan.capacity p.field*p.keys.length : Nat))) :
    ∀ e ∈ desc A G J p, Data W (e.2 : Int) := by
  have before := geo.before
  have next := geo.next
  have stop := geo.last
  have pt := geo.index p hp
  have room := geo.room p hp
  have mid := geo.mid p hp
  have high := geo.high p hp
  rw [KeyK.within_eq] at high
  unfold Plan.setup at mid
  have pow := Nat.two_pow_pos n
  intro e he
  rcases List.mem_append.mp he with ctrl | data
  · rcases List.mem_append.mp (words_val _ _ ctrl) with hs | hc
    · refine headers_fit p J (basisPtr p (G p)) (A.work p) (last.down (by omega)) ?_ ?_ e.2 hs
      · intro i hi
        have place := (banks.span p hp).2
        have part := (basisPtr_bounds p J (G p) i hi).2
        omega
      · intro i hi
        have := bits i hi
        omega
    · rw [List.mem_singleton.mp hc]
      exact capacity
  · have := ShiftK.dataWords_bound p.plan _ (words_val _ _ data)
    exact (last.down (j:=e.2) (by omega)).data

theorem block_fit (hj : 0 < J)
    (bits : ∀ p ∈ ps, ∀ i < J, 2*n+2*(p.maps i).bits+7 ≤ W)
    (whole : ∀ p ∈ ps, p.plan.Whole p.field)
    (dd : Data W (D : Int)) (dm : Data W (M : Int)) (dc : Data W (C : Int)) :
    ∀ e ∈ block A ps G J d b D M C, Data W (e.2 : Int) := by
  intro e he
  rw [block,List.mem_append,List.mem_append] at he
  rcases he with regs | gens | info
  · exact controls_fit geo last dd dm dc _ regs
  · obtain ⟨p,hp,word⟩ := List.mem_flatMap.mp gens
    have := bits p hp 0 hj
    exact bases_fit p J (by omega) _ (words_val _ _ word)
  · obtain ⟨p,hp,word⟩ := List.mem_flatMap.mp info
    have := bits p hp 0 hj
    exact desc_fit geo banks last p hp (bits p hp)
      (capacity_fit p (by omega) (whole p hp)) _ word

end MSSC.RAM.Flow.SpliceK
