import HeapBounds.PhysicalEarly
import HeapBounds.PhysicalRows

/-! A comparison history of either local construction is recoverable
from the strict marked order of its output. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false



theorem held_back (v : Val) (z : Staged) (q : z.held.win.known = false) :
    Pull v (earlyOrder z) (L31 z) := by
  apply branch (partner_back v z)
  obtain ⟨a,h,e,w,f⟩ := align_run v z.x z.held.win
  have eq : align7 z.x z.held.win = z.insert := by
    funext k
    simp [align7,q,Staged.insert]
  rw [eq] at e
  obtain ⟨t,g,b,p⟩ := resume v z a w
  let c := fun (j : Block) (k : Heap → Prog) =>
    early z.x z.held.win.root z.held.alt.root (attach z k) j
  refine ⟨t,_,e.seq (f:=c) b,fun u hu => ?_⟩
  obtain ⟨⟨d,l,m,r,s,n⟩,j⟩ := p u hu
  obtain ⟨a',i⟩ := f u d l
  exact ⟨⟨⟨⟨⟨a',m⟩,fun _ => r⟩,s⟩,n⟩,i.append j⟩

theorem twin_back (v : Val) (t : Twin31.Pair) (y : ℕ) :
    Pull v (Twin31.merge y t) (Twin31.both t) := by
  apply branch
  · refine (finish v y (core15 t.1) (.ready t.2)).map ?_
    rintro u ⟨a,b,g⟩
    exact ⟨⟨ready_back u _ a,ready_back u _ b⟩,g⟩
  · refine (finish v y (core15 t.2) (.ready t.1)).map ?_
    rintro u ⟨a,b,g⟩
    exact ⟨⟨ready_back u _ b,ready_back u _ a⟩,g⟩

theorem Pull.heard {v : Val} {q : Cmd Heap} {P : Condition} {t : Heap} {h : Log}
    (a : Pull v q P) (e : Executes q v h t) (u : Val) (p : sharp u t) :
    P u ∧ Heard u h := by
  obtain ⟨z,g,f,m⟩ := a
  have same := (trace_stop e (fun _ => .nil)).symm.trans (trace_stop f (fun _ => .nil))
  obtain ⟨rfl,rfl⟩ := unique_return e f (by rw [same])
  exact m u p

theorem held_log {i : Inventory31} (lab : i.labels.Perm (List.range 31))
    {σ : Ranks 31} (pick : i.picked (value σ)) (r : Run31 i σ)
    (u : Val) (h : sharp u r.output) : Heard u (r.buildLog ++ r.visitLog) := by
  have key := (type_two lab r.pre pick).2
  have kn : r.staged.held.win.known = false := by
    cases e : r.staged.held.win.known
    · rfl
    · cases t : r.staged.held.win.other.known <;> simp [kind,e,t] at key
  obtain ⟨pre,post⟩ := (held_back _ _ kn).heard r.visit u h
  exact (Exact.reverse r.pre u pre).append post

theorem twins_log {i : Twin31.Input} {σ : Ranks 31} (r : Twin31.Run i σ)
    (u : Val) (h : sharp u r.output) : Heard u (r.preLog ++ r.postLog) := by
  obtain ⟨⟨l,g⟩,post⟩ := (twin_back _ _ _).heard r.post u h
  obtain ⟨_,_,_,j,k,e,_,_,jl,kg⟩ := r.ready
  rw [e]
  exact ((jl u l).append (kg u g)).append post

end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.held_log
#print axioms HeapBounds.HeldVisit.Physical.twins_log
