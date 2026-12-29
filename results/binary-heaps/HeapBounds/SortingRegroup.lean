import HeapBounds.SortingPacking
import HeapBounds.SortingJobs

/-! Reindex the ordered forest by actual merge positions. All
constraints on disjoint rows are preserved by this permutation. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Truncation.Concrete Truncation.Concrete.Boundary Upper Upper.Realization
open Inventory.Lower.Sorting Inventory.Lower.Sorting.Parents
open scoped Classical
noncomputable section
set_option maxHeartbeats 300000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest

open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Sorting.Parents.Tickets
local instance : Fintype State := alphabet
set_option linter.concreteInstances false

variable {k : ℕ}


variable [LinearOrder State] (s : Sample k)

def column (b : Bool) := List.ofFn (fun i => source63 s i b)

theorem source_perm (hk : 6 ≤ k) :
    (column s true ++ column s false).Perm (List.ofFn (id : Top k → Top k)) := by
  have nd (b : Bool) : (column s b).Nodup :=
    List.nodup_ofFn.mpr (fun _ _ e => (separated63 s e).1)
  have dis : (column s true).Disjoint (column s false) := by
    intro x hx hy
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j,e⟩ := List.mem_ofFn.mp hy
    exact Bool.false_ne_true (separated63 s e).2
  rw [List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨nd true,nd false,fun _ hx _ hy h => dis hx (h.symm ▸ hy)⟩)
    (List.nodup_ofFn.mpr Function.injective_id)]
  intro x
  have m : expand x ∈ physical.used k s := (seen s _).mpr x.isLt
  obtain ⟨i,r,b,q,e⟩ := physical.route_onto k s (even_at hk s) ⟨_,m⟩
  let j : Index63 k := ⟨i.val,(route_time s i).mp (by rw [q]; rfl)⟩
  have z : link63 s j = r := Option.some.inj ((link_eq s j).symm.trans q)
  have w : source63 s j b = x := by
    apply Fin.ext
    change ((link63 s j).2 b).val = x.val
    rw [z,e]
    rfl
  rw [List.mem_append]
  apply iff_of_true _ (List.mem_ofFn.mpr ⟨x,rfl⟩)
  cases b
  · exact .inr (List.mem_ofFn.mpr ⟨j,w⟩)
  · exact .inl (List.mem_ofFn.mpr ⟨j,w⟩)

def leftPacked (x : Job63) := l.full x.u
def rightPacked (x : Job63) := l.full x.v

theorem rows_perm (hk : 6 ≤ k) :
    ((jobs63 s).map leftPacked ++ (jobs63 s).map rightPacked).Perm (rows s) := by
  have e := (source_perm s hk).map (fun i => l.full (row s i))
  simp only [column,List.map_append,List.map_ofFn] at e
  simp only [jobs63,List.map_ofFn]
  exact e

def rem63 (k : ℕ) := (List.range (2^k/64 - 1)).map single
def free63 (i : Job63) := single i.x

theorem residual_eq (hk : 6 ≤ k) : rem63 k ++ (jobs63 s).map free63 = residual k := by
  have l : 2^k/32-1 = (2^k/64-1) + 2^k/64 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add]
    norm_num
    have : 0 < 2^n := by positivity
    omega
  rw [residual,l,List.range_add,List.map_append]
  simp only [rem63,jobs63,List.map_ofFn,List.map_map]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [free63,job63]


end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.rows_perm
