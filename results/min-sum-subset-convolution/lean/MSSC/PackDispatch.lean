import MSSC.PackBatchTotal

/-! Sum the disjoint batches by the rank of the second prefix
mask and the index of the projected row. -/
namespace MSSC.Edition2.Dense
open Block Masks Kron Pack Covering.Quota Combinations

variable {m d r : Nat} {p : Sheet m d r}

structure Dispatch (p : Sheet m d r) where
  v : Pattern p
  bits : Nat
  base : p.L.R = 2^bits

namespace Dispatch
variable (s : Dispatch p)

abbrev count := ways s.v.z.n s.v.z.j
abbrev Group := Fin s.count
def mask (j : s.Group) := unrank s.v.z.n s.v.z.j j.val
def q (j : s.Group) := s.v.frame (s.mask j)
def u := s.v.b*s.bits
def batches (j : s.Group) := (s.q j).chunks s.u
abbrev Batch (j : s.Group) := Fin (s.batches j)

abbrev parcel (j : s.Group) (k : s.Batch j) : Parcel p :=
  ⟨s.v,s.bits,s.base,s.mask j,unrank_lt j.isLt,unrank_ones j.isLt,k.val,k.isLt⟩

def group (c : s.v.Place) : s.Group :=
  ⟨_,rank_lt (s.v.front c).wJ (s.v.front c).aJ⟩

theorem mask_group (c : s.v.Place) : s.mask (s.group c) = (s.v.front c).J :=
  unrank_rank (s.v.front c).wJ (s.v.front c).aJ

theorem mask_eq {j : s.Group} {c : s.v.Place} : (s.v.front c).J = s.mask j ↔ s.group c = j :=
  ⟨fun h => Fin.ext ((congrArg (rank s.v.z.n s.v.z.j) h).trans (rank_unrank j.isLt)),
    fun h => (s.mask_group c).symm.trans (congrArg s.mask h)⟩

theorem code_bound (c : s.v.Place) :
    (s.v.front c).code < 2^(s.q (s.group c)).width := by
  rw [q,s.mask_group]
  change _ < 2^ones s.v.z.n (s.v.front c).free
  rw [Cell.width]
  exact Cell.code_lt _

def batch (c : s.v.Place) : s.Batch (s.group c) :=
  let t := s.q (s.group c)
  ⟨_,t.batch_lt _ (t.row_lt (s.code_bound c))⟩

theorem at_group (f : s.v.Place → Int) (j : s.Group) (c : s.v.Place) :
    (total (s.batches j) fun k => if (s.parcel j k).belongs c then f c else 0) =
      if s.group c = j then f c else 0 := by
  by_cases h : s.group c = j
  · subst j
    rw [ite_eq_left rfl]
    have hit : (s.parcel (s.group c) (s.batch c)).belongs c :=
      ⟨(s.mask_group c).symm,rfl⟩
    refine (singleton (List.nodup_finRange _) _ (s.batch c) (List.mem_finRange _) ?_).trans
      (ite_eq_left hit)
    intro k hk
    split at hk
    next e => exact Fin.ext e.2.symm
    next => contradiction
  · rw [ite_eq_right h]
    apply absent
    intro k _
    exact ite_eq_right fun e => h (s.mask_eq.mp e.1)

theorem sum (f : s.v.Place → Int) :
    (total s.count fun j => total (s.batches j) fun k =>
      total (s.parcel j k).nTargets fun i => f ((s.parcel j k).target i).index) =
    total s.v.cellCount f := by
  have eq (j : s.Group) :
      (total (s.batches j) fun k =>
        total (s.parcel j k).nTargets fun i => f ((s.parcel j k).target i).index) =
      total s.v.cellCount fun c => if s.group c = j then f c else 0 := by
    refine (total_congr fun k => (s.parcel j k).subtotal f).trans ?_
    refine (total_flip (fun k : s.Batch j => fun c : s.v.Place =>
      if (s.parcel j k).belongs c then f c else 0)).trans ?_
    exact total_congr fun c => s.at_group f j c
  refine (total_congr eq).trans ?_
  rw [total_flip]
  apply total_congr
  intro c
  refine (singleton (List.nodup_finRange _) _ (s.group c) (List.mem_finRange _) ?_).trans
    (ite_eq_left rfl)
  intro j ne
  split at ne
  next e => exact e.symm
  next => contradiction

theorem trial (t : Trial) (o : Output) (l : Contraction.Leg) (i : Nat) :
    (total s.count fun j => total (s.batches j) fun k => t.batch o l (s.parcel j k) i) =
      t.result s.v o l i :=
  s.sum (fun c => t.amount s.v o l c i)

end Dispatch
end MSSC.Edition2.Dense
