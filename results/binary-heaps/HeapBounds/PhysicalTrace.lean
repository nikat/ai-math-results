import HeapBounds.PhysicalRename

/-! Each completed 31-key transcript is read on its original, uncompressed positions. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Encoding Upper Upper.Realization
open HeldSites HeldSites.Calendar HeldSites.Calendar.Matching Inventory
open Inventory.Lower.Fifteen Inventory.Lower.Fifteen.Allocation
open scoped Classical
noncomputable section
set_option maxHeartbeats 260000
set_option maxRecDepth 12000
set_option Elab.async false

variable {k : ℕ} {s t : Inventory.Sample k}



open Inventory.Lower (compress compress_le)

def move (ρ : ℕ → ℕ) (e : Obs) : Obs := ⟨ρ e.left,ρ e.right,e.answer⟩

theorem trace_move (e : Fin 31 ↪ Fin (2^k-1)) (s : Sample k) (p : Prog)
    (ok : Inside (List.range 31) (trace p (value (compress e s)))) :
    trace (p.relabel (labelMap e)) (value s) =
      (trace p (value (compress e s))).map (move (labelMap e)) := by
  induction p with
  | pure => rfl
  | cmp i j l r ih jh =>
    rw [trace] at ok
    obtain ⟨x,y⟩ := ok _ List.mem_cons_self
    have eq := labelMap_order (e:=e) (σ:=s) (τ:=compress e s) (compress_le e s)
      (List.mem_range.mp y) (List.mem_range.mp x)
    by_cases h : value (compress e s) i ≥ value (compress e s) j
    · have a : value s (labelMap e i) ≥ value s (labelMap e j) := eq.mp h
      rw [ite_eq_left h] at ok
      have u := ih (fun _ f => ok _ (List.mem_cons_of_mem _ f))
      simp only [Prog.relabel,trace,ite_eq_left h,ite_eq_left a,u,test,List.map_cons,move,
        decide_eq_true h,decide_eq_true a]
    · have a : ¬value s (labelMap e i) ≥ value s (labelMap e j) := eq.not.mp h
      rw [ite_eq_right h] at ok
      have u := jh (fun _ f => ok _ (List.mem_cons_of_mem _ f))
      simp only [Prog.relabel,trace,ite_eq_right h,ite_eq_right a,u,test,List.map_cons,move,
        decide_eq_false h,decide_eq_false a]

theorem move_inside (e : Fin 31 ↪ Fin (2^k-1)) {h : Log} (ok : Inside (List.range 31) h) :
    Inside (List.range (2^k-1)) (h.map (move (labelMap e))) := by
  have u (x) (hx : x ∈ List.range 31) : labelMap e x ∈ List.range (2^k-1) := by
    rw [labelMap_apply e (List.mem_range.mp hx)]
    exact List.mem_range.mpr (Fin.isLt _)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
  exact ⟨u _ (ok _ hb).1,u _ (ok _ hb).2⟩

theorem same_trace (p : Prog) (v w : Val) (ρ : ℕ → ℕ)
    (h : (trace p v).map (move ρ) = (trace p w).map (move ρ)) :
    trace p v = trace p w := by
  induction p with
  | pure => rfl
  | cmp i j l r ih jh =>
    by_cases a : v i ≥ v j <;> by_cases b : w i ≥ w j
    · simp only [trace,a,b,ite_true,List.map_cons,List.cons.injEq] at h
      simp [trace,a,b,test,ih h.2]
    · simp [trace,test,move,a,b] at h
    · simp [trace,test,move,a,b] at h
    · simp only [trace,a,b,ite_false,List.map_cons,List.cons.injEq] at h
      simp [trace,a,b,test,jh h.2]

def task (d : Bool) : Cmd Heap :=
  if d then HeldVisit.program local31 else Twin31.program Calendar.both

def allTrace (d : Bool) (σ : Ranks 31) := trace (task d stop) (value σ)

theorem all_inside (d : Bool) (σ : Ranks 31) : Inside (List.range 31) (allTrace d σ) := by
  have f : Finish (value σ) (List.range 31) (fun _ => True) 4 (List.range 31) stop :=
    fun _ _ _ => ⟨trivial,trivial⟩
  cases d
  · exact labels_used (Twin31.program_valid Calendar.inputs σ f).2
  · exact labels_used (HeldVisit.program_valid local_labels σ f).2

def fullProg (p : Slot k) (d : Bool) (s : Sample k) :=
  (task d stop).relabel (labelMap (p.site s))

theorem full_eq (p : Slot k) (d : Bool) (s : Sample k) :
    trace (fullProg p d s) (value s) = (allTrace d (p.ranks s)).map (move (labelMap (p.site s))) :=
  trace_move (p.site s) s (task d stop) (all_inside d _)

theorem full_inside (p : Slot k) (d : Bool) (s : Sample k) :
    Inside (List.range (2^k-1)) (trace (fullProg p d s) (value s)) := by
  rw [full_eq]
  exact move_inside _ (all_inside _ _)

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.full_eq
