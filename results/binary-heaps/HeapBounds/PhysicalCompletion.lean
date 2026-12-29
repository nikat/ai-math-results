import HeapBounds.PhysicalTrace

/-! The order of observations within each matched pair and its remaining exact charge. -/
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



def later (d : Bool) (σ : Ranks 31) :=
  if d then (actualRun local_labels σ).visitLog else (Twin31.run Calendar.inputs σ).postLog

theorem twin_record {i : Twin31.Input} {σ : Ranks 31} (u : Twin31.Run i σ) :
    Executes (Twin31.program i) (value σ) (Transfer31.order i σ ++ u.postLog) u.output := by
  have h : trace (i.build stop) (value σ) = u.preLog := by rw [u.pre.log,stop,trace,List.append_nil]
  rw [Transfer31.order,h]
  exact u.actual

theorem held_record {i : Inventory31} {σ : Ranks 31} (u : Run31 i σ) :
    Executes (HeldVisit.program i) (value σ) (history i σ ++ u.visitLog) u.output := by
  have h : trace (i.make stop) (value σ) = u.buildLog := by rw [u.pre.log,stop,trace,List.append_nil]
  rw [history,h]
  exact u.actual

theorem recorded (d : Bool) (σ : Ranks 31) :
    Executes (task d) (value σ) (Calendar.observed d σ ++ later d σ) (result d σ) := by
  cases d <;> simp only [task,result,later,Calendar.observed,Calendar.trail,Bool.false_eq_true,
    ite_false,ite_true]
  · exact twin_record (Twin31.run Calendar.inputs σ)
  · exact held_record (actualRun local_labels σ)

theorem result_known (d : Bool) (σ τ : Ranks 31) (e : allTrace d σ = allTrace d τ) :
    result d σ = result d τ :=
  (consume (k:=stop) (j:=stop) (recorded d σ) (recorded d τ) e).1

theorem twin_pre (a b : ReadyInput) (x : ℕ) (v : Val) :
    trace ((⟨x,a,b⟩ : Twin31.Input).build stop) v =
      trace (a.make stop) v ++ trace (b.make stop) v := by
  obtain ⟨u,h,e,_⟩ := a.build v
  obtain ⟨t,g,f,_⟩ := b.build v
  simp only [Twin31.Input.build,e.log,f.log,stop,trace,List.append_nil]

theorem held_pre (a b : SevenInput) (c : ReadyInput) (x y : ℕ) (v : Val) :
    trace ((⟨x,y,a,b,c⟩ : Inventory31).make stop) v =
      trace (orientTwo a b stop) v ++ trace (c.make stop) v := by
  obtain ⟨u,h,e,_⟩ := orientTwo_build a b v
  obtain ⟨t,g,f,_⟩ := c.build v
  simp only [Inventory31.make,e.log,f.log,stop,trace,List.append_nil]

theorem prefix_parts (d : Bool) (σ : Ranks 31) :
    Calendar.observed d σ = trace (stage d (scan Calendar.first)) (value σ) ++
      trace (stage false (scan Calendar.second)) (value σ) := by
  have l : scan Calendar.first = Calendar.both.left := rfl
  have r : scan Calendar.second = Calendar.both.right := rfl
  rw [l,r]
  cases d <;> simp only [Calendar.observed,Calendar.trail,Transfer31.order,history,stage,
    Bool.false_eq_true,ite_true,ite_false]
  · exact twin_pre Calendar.both.left Calendar.both.right Calendar.both.y (value σ)
  · exact held_pre local31.a local31.b local31.partner local31.x local31.y (value σ)

theorem parts (d : Bool) (σ : Ranks 31) :
    allTrace d σ = (trace (stage d (scan Calendar.first)) (value σ) ++
      trace (stage false (scan Calendar.second)) (value σ)) ++ later d σ := by
  rw [← prefix_parts]
  rw [allTrace,(recorded d σ).log,stop,trace,List.append_nil]

theorem first_keys : (scan Calendar.first).keys ⊆ List.range 31 := by decide +kernel
theorem second_keys : (scan Calendar.second).keys ⊆ List.range 31 := by decide +kernel

theorem prefix_move (p : Slot k) (s : Sample k) (q : Fin 15 ↪ Fin 31)
    (d : Bool) {x : ℕ} (hx : x < 2^k/16) (h : ∀ j, p.site s (q j) = pairSite s hx j)
    (ok : (scan q).keys ⊆ List.range 31) (mode : decide (Reserved s x) = d) :
    (trace (stage d (scan q)) (value (p.ranks s))).map (move (labelMap (p.site s))) =
      recorded15 s ⟨x,hx⟩ := by
  have u := trace_move (p.site s) s (stage d (scan q)) ((stage_inside _ _ _).sub ok)
  rw [rename_stage,scan_eq hx _ _ h] at u
  change _ = trace (stage (decide (Reserved s x)) (fromRow s hx)) (value s)
  rw [mode]
  exact u.symm

def before15 (p : Slot k) (s : Sample k) :=
  recorded15 s ⟨p.i,p.left⟩ ++ recorded15 s ⟨p.j,p.right⟩

theorem two_prefix (p : Slot k) (d : Bool) (s : Sample k) (a : p.enabled d s) :
    ∃ r, trace (fullProg p d s) (value s) = before15 p s ++ r ∧ r.length = p.charge d s := by
  have m : decide (Reserved s p.i) = d := by
    cases d
    · exact decide_eq_false (show ¬Reserved s p.i from a.1.2)
    · exact decide_eq_true (show Reserved s p.i from a.1)
  have n : decide (Reserved s p.j) = false := decide_eq_false a.2.2
  have u := prefix_move p s Calendar.first d p.left (first_at s p.left p.right p.diff p.last)
    first_keys m
  have v := prefix_move p s Calendar.second false p.right
    (second_at s p.left p.right p.diff p.last) second_keys n
  rw [full_eq,parts,List.map_append,List.map_append,u,v]
  exact ⟨_,rfl,by rw [List.length_map]; cases d <;> rfl⟩

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.two_prefix
