import MSSC.SpliceSize

/-! All stages share a single directory pointer. Space for the stream
below it and the jobs above it is chosen using two separate maxima.
Both maxima default to zero when there are no stages. -/
namespace MSSC.RAM.Flow.SpliceK.Layout
open ArchiveK Covering Covering.Bundle LetterK MosaicK PanelK.Design

variable {n s r w K N digit J cap : Nat} {L : Spec s r} {A : MountK.Plan n}

private def maximum (f : Fin J → Nat) := ((List.finRange J).map f).max?.getD 0

private theorem le_maximum (f : Fin J → Nat) (i : Fin J) : f i ≤ maximum f := by
  have hit := List.mem_map_of_mem (f:=f) (List.mem_finRange i)
  unfold maximum
  cases h : ((List.finRange J).map f).max? with
  | none => rw [List.max?_eq_none_iff.mp h] at hit; contradiction
  | some a => exact (List.max?_eq_some_iff.mp h).2 _ hit

private theorem maximum_le_sum (f : Fin J → Nat) :
    maximum f ≤ ((List.finRange J).map f).sum := by
  have aux (l : List Nat) (a : Nat) (mem : a ∈ l) : a ≤ l.sum := by
    induction l with
    | nil => contradiction
    | cons x xs ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp mem with rfl | h
      · exact Nat.le_add_right ..
      · exact Nat.le_trans (ih h) (Nat.le_add_left ..)
  unfold maximum
  cases h : ((List.finRange J).map f).max? with
  | none => exact Nat.zero_le _
  | some a => exact aux _ _ (List.max?_eq_some_iff.mp h).1

def d (n : Nat) := 135*2^n+6

def floor (ps : List (Part n)) (J : Nat) :=
  bottom ps (d n) J (ChunkK.space J)

variable (Z : Engine (L.R*2^L.t) L.xs.length L.ys.length (L.R*L.zs.length) s r K N w digit)
    (sheets : (i : Nat) → i < J → Sheet n i K w L)
    (ps : List (Part n))

def maxStream := maximum fun i : Fin J => (sheets i.val i.isLt).family.streamSize Z

def maxJobs := maximum fun i : Fin J =>
  ((sheets i.val i.isLt).family.allTasks Series.emptyPorts).length

def dir := floor ps J + maxStream Z sheets
def b := dir Z sheets ps + 13*(1+maxJobs sheets)
def x := b Z sheets ps + 10 + extent Z sheets ps

theorem left (i : Nat) (hi : i < J) :
    floor ps J + (sheets i hi).family.streamSize Z ≤ dir Z sheets ps :=
  Nat.add_le_add_left (le_maximum (fun k : Fin J =>
    (sheets k.val k.isLt).family.streamSize Z) ⟨i,hi⟩) _

theorem right (i : Nat) (hi : i < J) :
    dir Z sheets ps + 13*(1+((sheets i hi).family.allTasks Series.emptyPorts).length) ≤
      b Z sheets ps :=
  Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (le_maximum (fun k : Fin J =>
      ((sheets k.val k.isLt).family.allTasks Series.emptyPorts).length) ⟨i,hi⟩) _)) _

theorem next : floor ps J ≤ b Z sheets ps := by
  unfold b dir
  omega

theorem stop : b Z sheets ps + extent Z sheets ps = x Z sheets ps - 10 := by
  unfold x
  omega

theorem endAt (keys : ∀ p ∈ ps, (A.keys p).length = p.keys.length) :
    b Z sheets ps + (file (b Z sheets ps) (ArchiveK.entries
      (ChunkK.patches Z sheets A ps cap (d n) (x Z sheets ps) (dir Z sheets ps)) J)).length ≤
      x Z sheets ps - 10 := by
  rw [SpliceK.file_length Z sheets keys]
  exact Nat.le_of_eq (stop ..)

theorem endAt_plan :
    b Z sheets ps + (file (b Z sheets ps) (ArchiveK.entries
      (ChunkK.patches Z sheets (plan ps (d n) J (ChunkK.space J)) ps cap
        (d n) (x Z sheets ps) (dir Z sheets ps)) J)).length ≤ x Z sheets ps - 10 :=
  endAt Z sheets ps (fun _ _ => rfl)

theorem maxima_le :
    2*(maxStream Z sheets + 13*maxJobs sheets) ≤ extent Z sheets ps := by
  let f := fun k : Fin J => (sheets k.val k.isLt).family.streamSize Z
  let g := fun k : Fin J => ((sheets k.val k.isLt).family.allTasks Series.emptyPorts).length
  let h := fun k : Fin J => size (sheets k.val k.isLt) Z ps
  have total (ls : List (Fin J)) : (ls.map f).sum + 13*(ls.map g).sum ≤ (ls.map h).sum := by
    induction ls with
    | nil => simp
    | cons i is ih =>
      have step : f i + 13*g i ≤ h i := by unfold f g h size; omega
      simp only [List.map_cons,List.sum_cons]
      omega
  have aux := total (List.finRange J)
  have lo := maximum_le_sum f
  have hi := maximum_le_sum g
  change 2*(maximum f + 13*maximum g) ≤ 2*(J+((List.finRange J).map h).sum)
  omega

theorem x_parts (bits : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n)
    (shapes : ∀ p ∈ ps, p.plan.B.length ≤ 2^n) (stages : J*(n+4) ≤ 2^n) :
    x Z sheets ps ≤ d n+140*keyCount ps+155*(ps.length*2^n)+24+
      maxStream Z sheets+13*maxJobs sheets+extent Z sheets ps := by
  have := ChunkK.bottom_linear ps (d n) J bits shapes stages
  unfold x b dir floor
  omega

theorem x_le (bits : ∀ p ∈ ps, ∀ i < J, (p.maps i).bits ≤ n)
    (shapes : ∀ p ∈ ps, p.plan.B.length ≤ 2^n) (stages : J*(n+4) ≤ 2^n) :
    x Z sheets ps ≤ d n+140*keyCount ps+155*(ps.length*2^n)+24+
      extent Z sheets ps/2+extent Z sheets ps := by
  have := x_parts Z sheets ps bits shapes stages
  have := maxima_le Z sheets ps
  omega

end MSSC.RAM.Flow.SpliceK.Layout
