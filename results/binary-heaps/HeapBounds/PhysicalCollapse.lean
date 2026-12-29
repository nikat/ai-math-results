import HeapBounds.PhysicalFibre

/-! Recover the local observations from the labelled posterior. -/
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
set_option maxHeartbeats 150000

variable {k : ℕ} {s t : Inventory.Sample k} {d : Bool} {p : Slot k}

theorem twin_result {i : Twin31.Input} {σ τ : Ranks 31} (a : Twin31.Run i σ) (b : Twin31.Run i τ)
    (h : sharp (value τ) a.output) :
    trace (i.build stop) (value σ) = trace (i.build stop) (value τ) ∧ a.output = b.output := by
  have old := twins_log a _ h
  have q := recovered a.actual b.actual old
  have r := recovered a.pre b.pre (fun i hi => old i (List.mem_append_left _ hi))
  exact ⟨(trace_stop a.pre (fun _ => .nil)).trans
    (r.1.trans (trace_stop b.pre (fun _ => .nil)).symm),q.2⟩

theorem held_result {i : Inventory31} (lab : i.labels.Perm (List.range 31))
    {σ τ : Ranks 31} (a : Run31 i σ) (b : Run31 i τ) (pick : i.picked (value σ))
    (h : sharp (value τ) a.output) :
    trace (i.make stop) (value σ) = trace (i.make stop) (value τ) ∧ a.output = b.output := by
  have old := held_log lab pick a _ h
  have q := recovered a.actual b.actual old
  have r := recovered a.pre b.pre (fun i hi => old i (List.mem_append_left _ hi))
  exact ⟨(trace_stop a.pre (fun _ => .nil)).trans
    (r.1.trans (trace_stop b.pre (fun _ => .nil)).symm),q.2⟩

end
end HeapBounds.HeldVisit.Physical
