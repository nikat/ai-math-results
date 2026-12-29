import HeapBounds.PhysicalCompletion

/-! An actual comparison command for all physical groups, with its pointwise construction cost. -/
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



open Inventory.Lower (units norm)
open Inventory.Lower.Sorting.Runs (birth)

def plan31 (s : Sample k) (i : Matching.Top k) :=
  fullProg (chosen s i).1 (chosen s i).2 s

def recorded31 (s : Sample k) (i : Matching.Top k) := trace (plan31 s i) (value s)

theorem all_known (hk : 5 ≤ k) (e : notes s = notes t) (i : Matching.Top k) :
    chosen s i = chosen t i := by
  have b := note_book hk e
  exact stable _ _ (quota_eq b) (pool_eq b) _

theorem known_plan (hk : 5 ≤ k) (i : Matching.Top k) (s t : Sample k) (e : notes s = notes t) :
    plan31 s i = plan31 t i ∧ before15 (chosen s i).1 s = before15 (chosen t i).1 t := by
  have b := note_book hk e
  have h : recorded15 s = recorded15 t := congrArg Prod.snd e
  simp only [plan31,fullProg,before15,all_known hk e,b.toAlike.places,h,and_self]

theorem know_row (hk : 5 ≤ k) (i : Matching.Top k) (e : notes s = notes t)
    (q : recorded31 s i = recorded31 t i) : row s i = row t i := by
  let p := (chosen s i).1
  let d := (chosen s i).2
  have u : p.site s = p.site t := (note_book hk e).toAlike.places p
  simp only [recorded31,plan31,← all_known hk e i,full_eq] at q
  change (allTrace d (p.ranks s)).map (move (labelMap (p.site s))) =
    (allTrace d (p.ranks t)).map (move (labelMap (p.site t))) at q
  rw [← u] at q
  have x : allTrace d (p.ranks s) = allTrace d (p.ranks t) :=
    same_trace (task d stop) _ _ _ q
  have y : p.output d s = p.output d t := result_known d _ _ x
  unfold row
  rw [← all_known hk e i]
  change group (labelMap (p.site s)) (p.output d s) = group (labelMap (p.site t)) (p.output d t)
  rw [u,y]

theorem study31 (hk : 5 ≤ k) : Study (notes (k:=k)) row (fun s => ∑ i, fee31 s i) := by
  apply Study.batch
  intro i
  have a := Study.resume (a:=notes) (fun s : Sample k => plan31 s i)
    (fun s => before15 (chosen s i).1 s) (fun s => recorded31 s i) (fun s => fee31 s i)
    (known_plan hk i) (fun s => ⟨rfl,full_inside _ _ _,two_prefix _ _ _ (chosen_on s i)⟩)
  exact a.project (fun _ _ h => know_row hk i (congrArg Prod.fst h) (congrArg Prod.snd h))

def cost31 (s : Sample k) := (∑ i, fee7 s i) + (∑ i, fee15 s i) + ∑ i, fee31 s i

theorem normalized31 (s : Sample k) :
    units k (cost31 s) = birth (norm Matching.physical.charges) k s := by
  rw [cost31,units_add,units_add,fee7_eq,fee15_eq,amount31,birth,readyBase,← add_assoc]
  rfl

theorem initial_cmd (hk : 5 ≤ k) :
    ∃ p : Cmd (Matching.Top k → l.Group), ∀ s : Sample k, ∃ h,
      Executes p (value s) h (row s) ∧ Inside (List.range (2^k-1)) h ∧
      units k h.length = birth (norm Matching.physical.charges) k s := by
  obtain ⟨p,hp⟩ := ((study7 hk).join (study15 hk)).join (study31 hk)
  refine ⟨p (),?_⟩
  intro s
  obtain ⟨h,e,x,c⟩ := hp s
  exact ⟨h,e,x,(congrArg (units k) c).trans (normalized31 s)⟩

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.initial_cmd
