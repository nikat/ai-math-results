import HeapBounds.PhysicalStudy

/-! Resume a known prefix without paying for any previous comparison twice. -/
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



def report : Prog → Cmd Log
  | .pure _, f => f []
  | .cmp i j p q, f =>
    .cmp i j (report p (fun h => f (⟨i,j,true⟩ :: h)))
      (report q (fun h => f (⟨i,j,false⟩ :: h)))

theorem report_trace (p : Prog) (v : Val) : Executes (report p) v (trace p v) (trace p v) := by
  induction p with
  | pure _ => exact Executes.ret _ _
  | cmp i j p q hp hq =>
    by_cases h : v i ≥ v j
    · constructor
      · intro f
        simp only [report,Prog.run,trace,ite_eq_left h,test,decide_eq_true h,hp.out]
      · intro f
        simp only [report,trace,ite_eq_left h,test,decide_eq_true h,hp.log,List.cons_append]
    · constructor
      · intro f
        simp only [report,Prog.run,trace,ite_eq_right h,test,decide_eq_false h,hq.out]
      · intro f
        simp only [report,trace,ite_eq_right h,test,decide_eq_false h,hq.log,List.cons_append]

def strip : Prog → Log → Prog
  | p, [] => p
  | .pure t, _::_ => .pure t
  | .cmp _ _ p q, o::l => if o.answer then strip p l else strip q l

theorem unstrip {p : Prog} {v : Val} {l h : Log} (e : trace p v = l ++ h) :
    trace (strip p l) v = h := by
  induction l generalizing p with
  | nil => simpa [strip] using e
  | cons o l ih =>
    cases p with
    | pure => simp [trace] at e
    | cmp i j p q =>
      simp only [trace,List.cons_append,List.cons.injEq] at e
      obtain ⟨rfl,e⟩ := e
      by_cases t : v i ≥ v j
      · simp only [ite_eq_left t] at e
        simpa only [strip,test,decide_eq_true t,ite_true] using ih e
      · simp only [ite_eq_right t] at e
        simpa only [strip,test,decide_eq_false t,Bool.false_eq_true,ite_false] using ih e

variable {A : Type} {a : Sample k → A}

theorem Study.trace_of (p : Sample k → Prog)
    (stable : ∀ s t, a s = a t → p s = p t)
    (ok : ∀ s, Inside (List.range (2^k-1)) (trace (p s) (value s))) :
    Study a (fun s => trace (p s) (value s)) (fun s => (trace (p s) (value s)).length) := by
  let plan : A → Prog := fun u => if h : ∃ s, a s = u then p h.choose else .pure .nil
  have eq (s) : plan (a s) = p s := by
    have h : ∃ t, a t = a s := ⟨s,rfl⟩
    simp only [plan,dite_eq_left h,stable _ _ h.choose_spec]
  refine ⟨fun u => report (plan u),fun s => ⟨_,?_,ok s,rfl⟩⟩
  simp only [eq]
  exact report_trace _ _

theorem Study.resume (p : Sample k → Prog) (prior full : Sample k → Log)
    (c : Sample k → ℕ) (stable : ∀ s t, a s = a t → p s = p t ∧ prior s = prior t)
    (ok : ∀ s, trace (p s) (value s) = full s ∧ Inside (List.range (2^k-1)) (full s) ∧
      ∃ r, full s = prior s ++ r ∧ r.length = c s) : Study a (fun s => (a s,full s)) c := by
  let run (s) := strip (p s) (prior s)
  have known (s t) (h : a s = a t) : run s = run t := by
    obtain ⟨f,g⟩ := stable s t h
    simp only [run,f,g]
  have step (s) : full s = prior s ++ trace (run s) (value s) ∧
      (trace (run s) (value s)).length = c s ∧
      Inside (List.range (2^k-1)) (trace (run s) (value s)) := by
    obtain ⟨e,j,r,u,d⟩ := ok s
    rw [show trace (run s) (value s) = r from unstrip (e.trans u)]
    exact ⟨u,d,fun z hz => j _ (u.symm ▸ List.mem_append_right _ hz)⟩
  have st := Study.trace_of run known (fun s => (step s).2.2)
  have len : (fun s => (trace (run s) (value s)).length) = c := funext (fun s => (step s).2.1)
  rw [len] at st
  refine st.keep.project ?_
  intro s t h
  obtain ⟨z,m⟩ := Prod.mk.inj h
  exact Prod.ext z (by rw [(step s).1,(step t).1,(stable s t z).2,m])

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.Study.resume
