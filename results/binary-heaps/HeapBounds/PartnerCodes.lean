import HeapBounds.PartnerTransfer

/-!
# Identifying the output codes on actual scheduled sites

The two comparison programs use the same 31 coordinates. Their
post-build codes agree with the marks recorded in the enclosing
array at each ordinary position.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Lower (compress)
open HeapBounds.HeldVisit.Posterior.Exact (Price)
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Pair run)
open Encoding

theorem preparedCode {i : Inventory31} {v : Val} {t : Staged} {h : Log}
    (e : Executes i.make v h t) : t.ready.code = tag i.partner v := by
  obtain ⟨d,l,f,_⟩ := orientTwo_build i.a i.b v
  obtain ⟨z,r,g,_⟩ := i.partner.build v
  let k := fun (m : Duo) (a : Staged → Prog) =>
    i.partner.make (fun u => a ⟨i.x,i.y,m,u⟩)
  have q : Executes (k d) v r ⟨i.x,i.y,d,z⟩ :=
    ⟨fun j => g.out (fun u => j ⟨i.x,i.y,d,u⟩),fun j => g.log (fun u => j ⟨i.x,i.y,d,u⟩)⟩
  have b : Executes i.make v (l++r) ⟨i.x,i.y,d,z⟩ := f.seq (f:=k) q
  have same := (trace_stop e (fun _ => .nil)).symm.trans (trace_stop b (fun _ => .nil))
  obtain ⟨_,eq⟩ := unique_return e b (by rw [same])
  rw [eq]
  exact (read_ready g).1

theorem ordinaryCodes {i : Input} {v : Val} {t : Pair} {h : Log}
    (e : Executes i.build v h t) :
    t.1.code = tag i.left v ∧ t.2.code = tag i.right v := by
  obtain ⟨a,l,f,_⟩ := i.left.build v
  obtain ⟨b,r,g,_⟩ := i.right.build v
  let k := fun (x : Ready) (m : Pair → Prog) => i.right.make (fun y => m (x,y))
  have q : Executes (k a) v r (a,b) :=
    ⟨fun j => g.out (fun u => j (a,u)),fun j => g.log (fun u => j (a,u))⟩
  have m : Executes i.build v (l++r) (a,b) := f.seq (f:=k) q
  have same := (trace_stop e (fun _ => .nil)).symm.trans (trace_stop m (fun _ => .nil))
  obtain ⟨_,eq⟩ := unique_return e m (by rw [same])
  rw [eq]
  exact ⟨(read_ready f).1,(read_ready g).1⟩

variable {k : ℕ}

def Slot.ranks (p : Slot k) (s : Sample k) := compress (p.site s) s

theorem held_code (p : Slot k) (s : Sample k) :
    (actualRun local_labels (p.ranks s)).staged.ready.code = readCode (Allocation.row s p.j) :=
  (preparedCode (actualRun local_labels (p.ranks s)).pre).trans
    (read_second s s p.left p.right p.diff p.last).2

theorem pair_codes (p : Slot k) (s : Sample k) :
    let z := (Posterior.Exact.Twin31.run inputs (p.ranks s)).stage
    z.1.code = readCode (Allocation.row s p.i) ∧ z.2.code = readCode (Allocation.row s p.j) := by
  obtain ⟨i,j⟩ := ordinaryCodes (Posterior.Exact.Twin31.run inputs (p.ranks s)).pre
  exact ⟨i.trans (read_first s s p.left p.right p.diff p.last).2,
    j.trans (read_second s s p.left p.right p.diff p.last).2⟩

theorem held_active (hk : 4 ≤ k) (p : Slot k) (s : Sample k) (on : p.enabled true s) :
    local31.picked (value (p.ranks s)) :=
  held_match s hk on.1 on.2 p.last

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.held_code
#print axioms HeapBounds.HeldSites.Calendar.pair_codes
#print axioms HeapBounds.HeldSites.Calendar.held_active
