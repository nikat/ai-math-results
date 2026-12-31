import MSSC.ChunkLinked

/-! Exact word counts for the patch file and for the complete archive.
Neither the dimensional offsets nor the order of a packet's labels
affect these counts. -/
namespace MSSC.RAM.Flow.SpliceK
open ArchiveK Covering Covering.Bundle LetterK MosaicK PanelK.Design

variable {n i s r w K N digit J β cap d b x dir : Nat} {L : Spec s r}
    {A : MountK.Plan n} {G : Part n → Nat} {ps : List (Part n)}

def size (U : Sheet n i K w L)
    (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (ps : List (Part n)) :=
  2+(2*keyCount ps+13*ps.length+
    (U.family.streamSize Z+13*(1+(U.family.allTasks Series.emptyPorts).length)))

variable (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)

def extent (ps : List (Part n)) :=
  2*(J+((List.finRange J).map fun i => size (sheets i.val i.isLt) Z ps).sum)

theorem patch_length (U : Sheet n i K w L) (keys : ∀ p ∈ ps, (A.keys p).length = p.keys.length) :
    (ChunkK.patch U Z A ps J cap d x dir).length = size U Z ps := by
  unfold ChunkK.patch
  dsimp only
  rw [MountK.Plan.state_length,U.family.cells_size,
    List.map_congr_left (g:=fun p => p.keys.length) keys]
  rfl

theorem entries_reverse (R : Nat → Patch) (J : Nat) :
    entries R J = ((List.finRange J).map fun i => R i.val).reverse := by
  unfold ArchiveK.entries
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp [List.getElem_ofFn,List.getElem_reverse,List.getElem_map,List.getElem_finRange]

theorem file_length (keys : ∀ p ∈ ps, (A.keys p).length = p.keys.length) :
    (file b (entries (ChunkK.patches Z sheets A ps cap d x dir) J)).length =
      extent Z sheets ps := by
  rw [ArchiveK.file_length,entries_reverse,List.length_reverse,List.length_map,
    List.length_finRange,List.map_reverse,List.sum_reverse,List.map_map]
  unfold extent
  apply congrArg (fun l : List Nat => 2*(J+l.sum))
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def,ChunkK.patches,dite_eq_left i.isLt]
  exact patch_length Z (sheets i.val i.isLt) keys

def overhead (ps : List (Part n)) (J : Nat) :=
  9+(ps.map fun p => (bases p J).length).sum+6*shapeCount ps+ps.length*(4*J+4+2*n)

theorem descriptors_length (A : MountK.Plan n) (ps : List (Part n)) (G : Part n → Nat)
    (J : Nat) :
    (ps.flatMap (desc A G J)).length = 6*shapeCount ps+ps.length*(4*J+3+2*n) := by
  unfold shapeCount
  induction ps with
  | nil => simp
  | cons p ps ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.map_cons,List.sum_cons,List.length_cons,
      Nat.succ_mul ps.length,desc,List.length_append,MountK.words_length,MountK.words_length,
      List.length_append,headers_length,List.length_singleton,ShiftK.dataWords_length]
    omega

theorem block_length (A : MountK.Plan n) (ps : List (Part n)) (G : Part n → Nat)
    (J d b D M C : Nat) :
    3+(block A ps G J d b D M C).length = overhead ps J := by
  rw [block,List.length_append,List.length_append,descriptors_length,List.length_flatMap,
    controls,List.length_cons,List.length_append,MountK.words_length,MountK.words_length,
    List.length_cons (a:=ps.length),List.length_map,overhead]
  simp only [MountK.words_length,List.length_cons,List.length_nil]
  rw [show 4*J+4+2*n = 4*J+3+2*n+1 by omega,Nat.mul_succ]
  omega

theorem writes_length (keys : ∀ p ∈ ps, (A.keys p).length = p.keys.length) :
    (ChunkK.writes Z sheets A ps G β cap d b x dir).length =
      overhead ps J + extent Z sheets ps := by
  rw [ChunkK.writes,package,List.length_append,List.length_append,MountK.words_length,
    file_length Z sheets keys,← Nat.add_assoc]
  exact congrArg (fun k => k + extent Z sheets ps) (block_length ..)

theorem overhead_le_bottom (ps : List (Part n)) (d J : Nat) (space : Part n → Nat) :
    d + overhead ps J ≤ bottom ps d J space + 8 := by
  have h := Nat.mul_le_mul_left ps.length
    (show 4*J+4+2*n ≤ 40+4*J+4*n+18*2^n by omega)
  rw [overhead,bottom_eq]
  omega

theorem writes_le (keys : ∀ p ∈ ps, (A.keys p).length = p.keys.length)
    (room : bottom ps d J (ChunkK.space J) ≤ b)
    (stop : b+extent Z sheets ps ≤ x-10) :
    d + (ChunkK.writes Z sheets A ps G β cap d b x dir).length + 2 ≤ x := by
  have h := overhead_le_bottom ps d J (ChunkK.space J)
  have positive : 0 < bottom ps d J (ChunkK.space J) := by rw [bottom_eq]; omega
  rw [writes_length Z sheets keys]
  omega

end MSSC.RAM.Flow.SpliceK
