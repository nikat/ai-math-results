import HeapBounds.PhysicalSevens

/-! Fill the chosen fifteen-key rows, preserving the missing insertion on the reserved ones. -/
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



abbrev Mid (k : ℕ) := Fin (2^k/16)

def stage (held : Bool) (a : ReadyInput) : Prog :=
  if held then orientTwo a.a a.b stop else a.make stop
def planned (s : Sample k) (i : Mid k) := stage (decide (Reserved s i.val)) (fromRow s i.isLt)
def recorded15 (s : Sample k) (i : Mid k) := trace (planned s i) (value s)
def notes (s : Sample k) := (recorded7 s,recorded15 s)
def prior7 (a : ReadyInput) (v : Val) :=
  trace (a.a.make stop) v ++ trace (a.b.make stop) v
def previous (s : Sample k) (i : Mid k) := prior7 (fromRow s i.isLt) (value s)
def fee15 (s : Sample k) (i : Mid k) :=
  let t := Allocation.row s i.val
  1 + (if Reserved s i.val then 0 else pathCharge (marks t.a) (marks t.b) (observe t.x t.a t.b))

theorem stage_known (hk : 5 ≤ k) (i : Mid k) (e : recorded7 s = recorded7 t) :
    planned s i = planned t i ∧ previous s i = previous t i := by
  have h := same7 hk e
  have p : pairSite s i.isLt = pairSite t i.isLt := by
    unfold pairSite
    dsimp only
    simp only [h.sources]
  have r (s : Sample k) :
      previous s i = recorded7 s (source s (2*i.val)) ++ recorded7 s (source s (2*i.val+1)) := by
    have u := (source_spec s (2*i.val) (by have := i.isLt; omega)).1
    have v := (source_spec s (2*i.val+1) (by have := i.isLt; omega)).1
    simp only [previous,prior7,(pair_sevens s i.isLt).1,(pair_sevens s i.isLt).2,
      recorded7,initial,dite_eq_left u,dite_eq_left v]
  exact ⟨by simp only [planned,fromRow,p,h.reserved],by rw [r,r,e,h.sources,h.sources]⟩

theorem pair_input (s : Sample k) {i : ℕ} (hi : i < 2^k/16) :
    (fromRow s hi).keys ⊆ List.range (2^k-1) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact List.mem_range.mpr ((pairSite s hi 0).isLt)
  rw [(pair_sevens s hi).1,(pair_sevens s hi).2] at hx
  rcases List.mem_append.mp hx with l|r
  · exact atSeven_keys _ l
  · exact atSeven_keys _ r

theorem stage_inside (a : ReadyInput) (v : Val) (d : Bool) :
    Inside a.keys (trace (stage d a) v) := by
  cases d with
  | true =>
    obtain ⟨t,l,g,n,e,_⟩ := orientTwo_build a.a a.b v
    change Inside _ (trace (orientTwo a.a a.b stop) v)
    rw [g.log,stop,trace,List.append_nil]
    exact n.uses.sub (fun _ h => List.mem_cons_of_mem _ (e.mem_iff.mp h))
  | false =>
    obtain ⟨t,l,g,n,e⟩ := a.build v
    change Inside _ (trace (a.make stop) v)
    rw [g.log,stop,trace,List.append_nil]
    exact n.uses.sub (fun _ h => e.mem_iff.mp h)

theorem stage_prefix (a : ReadyInput) (v : Val) (d : Bool) :
    ∃ r, trace (stage d a) v = prior7 a v ++ r ∧
      r.length = 1 + (if d then 0 else pathCharge (marks (a.a.view v)) (marks (a.b.view v))
        (observe (v a.x) (a.a.view v) (a.b.view v))) := by
  obtain ⟨x,l,f,_⟩ := a.a.build v
  obtain ⟨y,m,g,_⟩ := a.b.build v
  have h (c : Block → Block → Prog) :
      trace (a.a.make fun x => a.b.make (c x)) v = prior7 a v ++ trace (c x y) v := by
    simp only [prior7,f.log,g.log,stop,trace,List.append_nil,List.append_assoc]
  cases d with
  | true =>
    let c := fun (u w : Block) => greater u.root w.root (stop (Duo.mk u w)) (stop (Duo.mk w u))
    refine ⟨_,h c,?_⟩
    simp [c,stop,greater,trace]
  | false =>
    let c := fun (u w : Block) => fillReady a.x u w stop
    have eq : trace (a.make stop) v = prior7 a v ++ trace (c x y) v := h c
    refine ⟨_,eq,?_⟩
    obtain ⟨z,b,g,_⟩ := a.build v
    have n := (read_ready g).2
    have len : (trace (a.make stop) v).length = b.length := by
      rw [g.log,stop,trace,List.append_nil]
    rw [eq, List.length_append,prior7,List.length_append,seven_len,seven_len,n,
      OrdinaryFifteen.total,OrdinaryFifteen.price] at len
    exact Nat.add_left_cancel len

theorem stage_ok (s : Sample k) (i : Mid k) :
    ∃ r, recorded15 s i = previous s i ++ r ∧ r.length = fee15 s i := by
  obtain ⟨x,a,b⟩ := row_values s i.isLt
  obtain ⟨r,h,c⟩ := stage_prefix (fromRow s i.isLt) (value s) (decide (Reserved s i.val))
  rw [x,a,b] at c
  exact ⟨r,h,by simpa only [fee15,decide_eq_true_eq] using c⟩

theorem study15 (hk : 5 ≤ k) : Study (recorded7 (k:=k)) notes (fun s => ∑ i, fee15 s i) := by
  apply Study.keep
  apply Study.batch
  intro i
  have b := Study.resume (a:=recorded7) (fun s : Sample k => planned s i) (fun s => previous s i)
    (fun s => recorded15 s i) (fun s => fee15 s i)
    (fun _ _ e => stage_known hk i e)
    (fun s => ⟨rfl,(stage_inside _ _ _).sub (pair_input s i.isLt),stage_ok s i⟩)
  exact b.project (fun _ _ h => congrArg Prod.snd h)

end
end HeapBounds.HeldVisit.Physical


#print axioms HeapBounds.HeldVisit.Physical.study15
