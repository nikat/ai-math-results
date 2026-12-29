import HeapBounds.PartnerProgram

/-!
# Conditional law for two ordinary rows

The observed histories fix both fifteen-key subtrees, leaving a
fair comparison between their roots. Either orientation leads to
the ordinary vacant fill with the losing side retained.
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

variable {s : Sample} {y : ℕ} {t : Pair} {a b : Ready}

theorem choice (z : Draw s (labels y (a,b)) (both (a,b))) :
    2 * (high s a.root b.root).card = s.card ∧
    Window (high s a.root b.root) y a ∧ Window (low s a.root b.root) y b := by
  have q := z.discard ((local15 a).both (local15 b))
  have i : a.root ∈ labels y (a,b) :=
    List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)
  have j : b.root ∈ labels y (a,b) :=
    List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  have ne : a.root ≠ b.root := (List.nodup_append.mp q.unique).2.2 _ List.mem_cons_self
    _ List.mem_cons_self
  refine ⟨q.fair (local15 _) (local15 _) (fun _ h => h.1) (fun _ h => h.1) rfl,
    ⟨b.keys,L15 b,rfl,local15 _,?_⟩,⟨a.keys,L15 a,rfl,local15 _,?_⟩⟩
  · apply (z.win i j).convert .rfl
    intro v
    rw [higher_append]
    exact ⟨fun h => ⟨⟨h.1.1.1,(larger h.1.2.1).mpr h.2⟩,h.1.1.2,h.1.2⟩,
      fun h => ⟨⟨⟨h.1.1,h.2.1⟩,h.2.2⟩,(larger h.2.2.1).mp h.1.2⟩⟩
  · apply (z.below_of i j ne).convert (List.perm_append_comm.cons _)
    intro v
    rw [higher_append]
    exact ⟨fun h => ⟨⟨h.1.2.1,(larger h.1.1.1).mpr h.2⟩,h.1.2.2,h.1.1⟩,
      fun h => ⟨⟨h.2.2,⟨h.1.1,h.2.1⟩⟩,(larger h.2.2.1).mp h.1.2⟩⟩

theorem price (j k : ℕ) (g : Price) :
    (Boundary.Paid.pair j k).price g = 1 +
      Prob.half.combine (vacant (Boundary.code j) (Boundary.code k) g)
        (vacant (Boundary.code k) (Boundary.code j) g) := by
  unfold vacant
  rw [← Step.mix_price]
  simp only [Boundary.Paid.pair,Step.lift,Step.tests,Step.pay,Step.price,Nat.cast_one]
  ring

theorem measured (z : Draw s (labels y t) (both t)) (p : Storage.Sound t.1)
    (q : Storage.Sound t.2) {f g : Price} (rel : Related r31.state f g) :
    Means s (merge y t) f ((Boundary.Paid.pair t.1.code t.2.code).price g) := by
  obtain ⟨half,hl,hr⟩ := choice (a:=t.1) (b:=t.2) z
  have i := Storage.ready_code _ p
  have j := Storage.ready_code _ q
  rw [price]
  exact Means.branch (by decide : 0 < 2) half
    ((closed_all hl (.ready t.2) f).changePrice (law31.vacant true (.d i j) rel))
    ((closed_all hr (.ready t.1) f).changePrice (law31.vacant true (.d j i) rel))

variable {i : Input} {h : Log} {σ : Ranks 31} (lab : i.keys.Perm (List.range 31))
    (e : Executes i.build (value σ) h t) (c : Built i t h)

def actual (s : Sample) (hs : s.Nonempty) : Step thirtyOne.S 17 where
  out := (rankSet s hs).map fun τ => read31 (run lab τ).output
  fee := (rankSet s hs).eval fun τ => (run lab τ).postLog.length
  cap := (rankSet s hs).bounds fun τ => by
    have h := (run lab τ).tests
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast h.trans (by decide : 8 ≤ 17)⟩

theorem joint_actual (s : Sample) (hs : s.Nonempty) (f : Price) :
    (actual lab s hs).price f = (rankSet s hs).eval (fun τ =>
      ((run lab τ).postLog.length : ℝ) + f (read31 (run lab τ).output)) := by
  rw [Dist.add]
  rfl

include e in
theorem supported : (paths 31 (i.build stop) h).Nonempty := by
  exact ⟨σ,(mem_paths σ).mpr (by unfold stop; rw [e.log,trace,List.append_nil])⟩

include e in
theorem stages {τ : Ranks 31} (ht : τ ∈ paths 31 (i.build stop) h) :
    (run lab τ).stage = t := by
  have p := (mem_paths τ).mp ht
  rw [(run lab τ).pre.log,stop,trace,List.append_nil] at p
  exact (unique_return e (run lab τ).pre p).2.symm

include c in
theorem agrees : Agree r31.state (actual lab (paths 31 (i.build stop) h) (supported e))
    (Boundary.Paid.pair t.1.code t.2.code) := by
  intro f g rel
  rw [joint_actual]
  let s := paths 31 (i.build stop) h
  let F := fun τ => ((run lab τ).postLog.length : ℝ) + f (read31 (run lab τ).output)
  change (∑ τ ∈ s, F τ) / (s.card : ℝ) = _
  rw [measured (draw e c) c.2.1 c.2.2.1 rel F ?_]
  · have nz : (s.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (supported e)).ne'
    field_simp
    exact mul_comm _ _
  · intro τ ht n o d
    have m := (run lab τ).post
    rw [stages lab e ht] at m
    have n' := d.cost
    rw [m.cost,finish,Prog.cost,add_zero] at n'
    unfold F
    rw [n',Gives.same m d]

end Twin31
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Twin31.choice
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Twin31.measured
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Twin31.agrees
