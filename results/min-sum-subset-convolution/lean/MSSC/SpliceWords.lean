import MSSC.ChunkLinked

/-! Width of the archive image follows from the location of its last
word and the bounds on values in the individual trial patches. -/
namespace MSSC.RAM.Flow.SpliceK
open ArchiveK

variable {H W J a b x : Nat} {R : Nat → Patch}

private theorem pointers_bound (rs : List Patch) (a : Nat) :
    ∀ y ∈ pointers a rs, y ≤ a+(body rs).length := by
  induction rs generalizing a with
  | nil => simp [pointers]
  | cons r rs ih =>
    rw [pointers,body,List.flatMap_cons,← body,List.length_append,List.length_cons,
      SweepK.pairs_length]
    intro y hy
    rcases List.mem_cons.mp hy with rfl | mem
    · omega
    · have := ih _ y mem
      omega

private theorem body_fit (rs : List Patch) (last : Addr H W x)
    (length : (body rs).length ≤ x)
    (fit : ∀ r ∈ rs, ∀ e ∈ r, e.1 ≤ x ∧ Data W (e.2 : Int)) :
    ∀ y ∈ body rs, Data W (y : Int) := by
  intro y hy
  obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp hy
  rcases List.mem_cons.mp mem with rfl | data
  · rw [body_length] at length
    obtain ⟨left,right,eq⟩ := List.mem_iff_append.mp hr
    rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons] at length
    exact (last.down (j:=r.length) (by omega)).data
  · obtain ⟨e,he,hit⟩ := List.mem_flatMap.mp data
    have valid := fit r hr e he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl
    · exact (last.down valid.1).data
    · exact valid.2

theorem file_fit (last : Addr H W x)
    (patches : ∀ i < J, ∀ e ∈ R i, e.1 < b ∧ Data W (e.2 : Int))
    (endAt : b+(file b (entries R J)).length ≤ x-10) :
    ∀ y ∈ file b (entries R J), Data W (y : Int) := by
  rw [file,List.length_append,pointers_length] at endAt
  intro y hy
  rcases List.mem_append.mp hy with ptr | data
  · have := pointers_bound _ _ y ptr
    exact (last.down (j:=y) (by omega)).data
  · refine body_fit (entries R J) last (by omega) ?_ y data
    intro r hr e he
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
    obtain ⟨lo,value⟩ := patches (J-1-j.val) (by have := j.isLt; omega) e he
    exact ⟨by omega,value⟩

end MSSC.RAM.Flow.SpliceK
