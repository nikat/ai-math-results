import HeapBounds.PhysicalSharp
import HeapBounds.PhysicalReverse

/-! On a matched site, satisfying the transported forest recovers
both the initial observations and the final physical output. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower (compress compress_le)

variable {k : ℕ} {s t : Inventory.Sample k} {d : Bool} {p : Slot k}

theorem transport {a : Heap} {v : Val} (h : Valid v 4 a)
    (perm : a.keys.Perm (List.range 31)) (e : Fin 31 ↪ Fin (2^k-1)) (t : Inventory.Sample k) :
    (l.full (group (labelMap e) a)).holds (value t) ↔ sharp (value (compress e t)) a := by
  rw [exact_order h]
  let u := l.full (group id a)
  have eq (w : Val) : u.holds w ↔ sharp w a := exact_order h id w
  have lab : u.keys.Perm (List.range 31) := by
    have q := exact_keys h id
    rw [List.map_id] at q
    exact q.trans perm
  rw [← eq,← eq]
  symm
  apply u.localTo
  intro i hi j hj
  rw [gt_iff_lt,gt_iff_lt,← not_le,← not_le]
  exact not_congr (labelMap_order (e:=e) (σ:=t) (τ:=compress e t) (compress_le e t)
    (List.mem_range.mp (lab.mem_iff.mp hi)) (List.mem_range.mp (lab.mem_iff.mp hj)))

theorem meets (p : Slot k) (d : Bool) (s : Inventory.Sample k) :
    (l.full (group (labelMap (p.site s)) (p.output d s))).holds (value s) :=
  (transport (valid_at p d s) (perm_at p d s) _ _).mpr
    (rank_strict (valid_at p d s) (perm_at p d s))

theorem recovered {A : Type} {q : Cmd A} {v w : Val} {a b : A} {h g : Log}
    (e : Executes q v h a) (f : Executes q w g b) (t : Heard w h) : h = g ∧ a = b := by
  have a := trace_stop e (fun _ => .nil)
  have b := trace_stop f (fun _ => .nil)
  have pre : h <+: trace (q (fun _ => .pure .nil)) v := by rw [a]
  have p := (replay pre w).mpr t
  rw [b] at p
  exact unique_return e f p

def result (d : Bool) (t : Ranks 31) : Heap :=
  if d then (actualRun local_labels t).output else (Twin31.run inputs t).output

end
end HeapBounds.HeldVisit.Physical
