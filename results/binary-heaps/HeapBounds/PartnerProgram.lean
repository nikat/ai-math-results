import HeapBounds.PartnerPair

/-!
# A thirty-one-key program for the two ordinary rows

Compare the two prepared roots and insert y on the winning side.
The output, comparison charge and deferred tests are read from the
same run.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section
namespace Exact
open HeapBounds.OrdinaryFifteen (down7 put7)
open Encoding
open Boundary (u d)
open HeapBounds.Truncation.Concrete.Swap

namespace Twin31

def merge (y : ℕ) (t : Pair) : Cmd Heap :=
  fun k => greater t.1.root t.2.root (directed y (.ready t.1) (.ready t.2) k)
    (directed y (.ready t.2) (.ready t.1) k)

def program (i : Input) : Cmd Heap :=
  fun k => i.build fun t => merge i.y t k

variable {i : Input} {h : Log} {σ : Ranks 31} {t : Pair}
    {k : Heap → Prog} {P : Tree → Prop}

theorem visit_valid (e : Executes i.build (value σ) h t) (b : Built i t h)
    (f : Finish (value σ) (List.range 31) P 4 (List.range 31) k) :
    Check (value σ) (List.range 31) P (merge i.y t k) := by
  have ok := follows e
  obtain ⟨p,_,_,l,r,rfl,j,h',_⟩ := b
  have a := apply_ready (v:=value σ) (fun _ hm => ok _ (List.mem_append_left _ hm)) j.edges
  have c := apply_ready (v:=value σ) (fun _ hm => ok _ (List.mem_append_right _ hm)) h'.edges
  have ia : t.1.keys ⊆ List.range 31 :=
    fun _ hm => p.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
  have ib : t.2.keys ⊆ List.range 31 :=
    fun _ hm => p.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_append_right _ hm))
  have iy : i.y ∈ List.range 31 := p.mem_iff.mp List.mem_cons_self
  apply check_gt (ia List.mem_cons_self) (ib List.mem_cons_self)
  · intro g
    exact directed_valid a c.valid g.le ia iy (f.reorder p)
  · intro g
    exact directed_valid c a.valid g ib iy (f.reorder ((List.perm_append_comm.cons _).trans p))

theorem program_valid (lab : i.keys.Perm (List.range 31)) (σ : Ranks 31)
    (f : Finish (value σ) (List.range 31) P 4 (List.range 31) k) :
    Check (value σ) (List.range 31) P (program i k) := by
  obtain ⟨t,h,e,b⟩ := prepare (value σ) lab
  exact attach_checked (f:=fun a => merge i.y a k) e (inside b) (visit_valid e b f)

structure Run (i : Input) (σ : Ranks 31) where
  stage : Pair
  preLog : Log
  postLog : Log
  output : Heap
  pre : Executes i.build (value σ) preLog stage
  ready : Built i stage preLog
  post : Executes (merge i.y stage) (value σ) postLog output
  tests : postLog.length ≤ 8
  valid : Valid (value σ) 4 output
  perm : output.keys.Perm (List.range 31)

variable (lab : i.keys.Perm (List.range 31))

theorem certify (lab : i.keys.Perm (List.range 31)) (σ : Ranks 31) :
    Nonempty (Run i σ) := by
  obtain ⟨t,h,e,b⟩ := prepare (value σ) lab
  have emit : Emits (value σ) 8 (merge i.y t) := Emits.gt Emits.direct Emits.direct
  obtain ⟨a,m,step,bound⟩ := emit
  let ok := fun z : Heap => Valid (value σ) 4 z ∧ z.keys.Perm (List.range 31)
  let test := fun z : Heap => Prog.pure (if ok z then Tree.nil else leaf 0)
  have verify : Finish (value σ) (List.range 31) (fun t => t = .nil) 4 (List.range 31) test :=
    fun _ valid perm => ⟨ite_eq_left (show ok _ from ⟨valid,perm⟩),trivial⟩
  have sound := (visit_valid e b verify).1
  change (merge i.y t test).run (value σ) = Tree.nil at sound
  rw [step.out] at sound
  have pair : ok a := by
    by_contra neg
    simp [test,neg,leaf,Prog.run] at sound
  exact ⟨⟨t,h,m,a,e,b,step,bound,pair.1,pair.2⟩⟩

def run (lab : i.keys.Perm (List.range 31)) (σ : Ranks 31) :=
  Classical.choice (certify lab σ)

def complete (i : Input) := program i repair

theorem Run.actual (a : Run i σ) :
    Executes (program i) (value σ) (a.preLog ++ a.postLog) a.output :=
  a.pre.seq (f := merge i.y) a.post

theorem Run.charge (a : Run i σ) :
    (complete i).cost (value σ) = a.preLog.length + a.postLog.length + debt a.output := by
  rw [complete,a.actual.cost,List.length_append,(settlement a.valid).cost]

theorem good {i : Input} (lab : i.keys.Perm (List.range 31)) :
    Good 31 shape31 (complete i) := by
  intro σ
  rw [shape31_keys]
  let post := fun t : Tree =>
    t.shape = shape31.shape ∧ t.keys.Perm (List.range 31) ∧ t.Heap (value σ)
  have f : Finish (value σ) (List.range 31) post 4 (List.range 31) repair := by
    intro a valid perm
    have c := settlement valid
    exact ⟨⟨same_shape c.shape shape31_perfect,c.keys.trans perm,c.good⟩,
      Prog.uses_mono _ _ _ _ c.uses (fun _ hi => perm.mem_iff.mp hi)⟩
  obtain ⟨⟨shape,keys,heap⟩,uses⟩ := program_valid lab σ f
  exact ⟨shape,keys,heap,uses⟩

theorem admissible {i : Input} (lab : i.keys.Perm (List.range 31)) :
    AdmissibleAt 31 (complete i) := by
  have perfect {n : ℕ} {t : Tree} (u : Perfect n t) : Complete n t := by
    induction u with
    | zero => exact .zero
    | step _ r l _ => exact .left l r
  have fit : Fits 31 shape31 := by
    rw [Fits,shape31_keys]
    exact ⟨List.nodup_range,fun _ hi => List.mem_range.mp hi⟩
  exact ⟨5,shape31,perfect shape31_perfect,fit,rfl,good lab⟩


end Twin31
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Twin31.program_valid
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Twin31.Run.charge
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Twin31.admissible
