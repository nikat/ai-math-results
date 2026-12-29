import HeapBounds.HeldEncoding
import HeapBounds.HeldCut

/-!
# Pointwise marked states and joint prices at a reachable cut

Both orders hand the same marked heap to their continuation. Thus
the comparison rebate may be applied to a price which depends on
any function of that marked heap.
-/
namespace HeapBounds.HeldVisit
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.OrdinaryFifteen Encoding Truncation.Concrete
noncomputable section

namespace Emits

theorem regular_resume {v : Val} (z : Staged) (t : Block) :
    Emits v 10 (fun k => regular z.x z.held.win.root z.held.alt.root (attach z k) t) := by
  by_cases high : t.known
  · simp only [regular,high,ite_true,attach]
    exact gt (guard.mono (by decide))
      (gt (direct.mono (by decide)) (direct.mono (by decide)))
  · simp only [regular,ite_eq_right high,attach]
    exact direct.mono (by decide)

theorem baseline {v : Val} (z : Staged) : Emits v 16 (ordinaryOrder z) := by
  let f : Block → Cmd Heap :=
    fun t k => regular z.x z.held.win.root z.held.alt.root (attach z k) t
  have bound (t : Block) : Emits v 10 (f t) := regular_resume z t
  have sub : Emits v 14 (fun k => z.insert fun t => f t k) := by
    unfold Staged.insert
    exact gt (plan7 bound _ _ _) (plan7 bound _ _ _)
  exact gt (alternative z) (sub.mono (by decide))

end Emits

variable {i : Inventory31} (lab : i.labels.Perm (List.range 31))
    {σ : Ranks 31} {h : Log} {z : Staged}
    (exec : Executes i.make (value σ) h z) (u : Prepared z h)

include exec in
theorem stage_equal {τ : Ranks 31} (ht : τ ∈ paths 31 (i.make stop) h) :
    (actualRun lab τ).staged = z := by
  have p := (mem_paths τ).mp ht
  rw [(actualRun lab τ).pre.log,stop,trace,List.append_nil] at p
  exact (unique_return exec (actualRun lab τ).pre p).2.symm

include exec u in
theorem same_marked {τ : Ranks 31} (ht : τ ∈ paths 31 (i.make stop) h) :
    ∃ g, Executes (ordinaryOrder z) (value τ) g (actualRun lab τ).output ∧
      g.length ≤ 16 := by
  classical
  obtain ⟨a,g,e,b⟩ := Emits.baseline (v := value τ) z
  have m := (actualRun lab τ).visit
  rw [stage_equal lab exec ht] at m
  let test : Heap → Prog := fun y => .pure (if y = a then .nil else leaf 0)
  have w := u.output (reach exec u stop) (attach z test) ht
  change (ordinaryOrder z test).run (value τ) = (earlyOrder z test).run (value τ) at w
  rw [e.out,m.out] at w
  have eq : (actualRun lab τ).output = a := by
    by_contra ne
    simp [test,Prog.run,ne,leaf] at w
  rw [eq]
  exact ⟨g,e,b⟩

include exec in
theorem cut_nonempty : (paths 31 (i.make stop) h).Nonempty := by
  rw [← histories exec]
  exact ⟨σ,by simp⟩

include exec u in
theorem joint_rebate (f : thirtyOne.S → ℝ) :
    (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty exec)).price f =
      (rankSet (paths 31 (i.make stop) h) (cut_nonempty exec)).eval
        (fun τ => ((ordinaryOrder z finish).cost (value τ) : ℝ) +
          f (read31 (actualRun lab τ).output)) - 1/58 := by
  rw [joint_actual,Dist.add,Dist.add,eq_sub_iff_add_eq]
  have saved := u.saved (reach exec u stop) (attach z finish)
  let s := paths 31 (i.make stop) h
  have cost (τ : Ranks 31) (ht : τ ∈ s) :
      (z.changed (attach z finish)).cost (value τ) =
        (actualRun lab τ).visitLog.length := by
    have e := (actualRun lab τ).visit
    rw [stage_equal lab exec ht] at e
    change (earlyOrder z finish).cost _ = _
    rw [e.cost,finish,Prog.cost,add_zero]
  have sum : (rankSet s (cut_nonempty exec)).eval
      (fun τ => ((ordinaryOrder z finish).cost (value τ) : ℝ)) -
      (rankSet s (cut_nonempty exec)).eval
      (fun τ => ((actualRun lab τ).visitLog.length : ℝ)) = 1/58 := by
    rw [← Dist.sub]
    refine Eq.trans ?_ saved
    apply congrArg (fun x : ℝ => x / (s.card : ℝ))
    apply Finset.sum_congr rfl
    intro τ ht
    rw [cost τ ht]
    rfl
  rw [← sum]
  ring

end
end HeapBounds.HeldVisit
#print axioms HeapBounds.HeldVisit.same_marked
#print axioms HeapBounds.HeldVisit.joint_rebate
