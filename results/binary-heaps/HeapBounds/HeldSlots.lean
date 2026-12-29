import HeapBounds.HeldMixture

/-!
# Slot probabilities for the partner actually opened

The winning and losing seven may be the two held sevens or the exposed
children of the ready fifteen. The test against the opened maximum
is the one performed by ordinary descent on the real labels.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section

def high (s : Sample) (x u : ℕ) := s.filter fun σ => value σ x > value σ u
def low (s : Sample) (x u : ℕ) := s.filter fun σ => ¬value σ x > value σ u

structure Slots (s : Sample) (x u w : ℕ) : Prop where
  exists_rank : s.Nonempty
  guard : 30 * (high s x u).card = s.card
  middle : 15 * (high (low s x u) x w).card = (low s x u).card

theorem Slots.eval {s : Sample} {x u w : ℕ} (e : Slots s x u w) (g : Statistic) :
    avg s g = (Prob.reciprocal 30).combine (avg (high s x u) g)
      ((Prob.reciprocal 15).combine (avg (high (low s x u) x w) g)
        (avg (low (low s x u) x w) g)) := by
  have q : (low s x u).Nonempty := by
    have pos := card_pos.mpr e.exists_rank
    have a := e.guard
    have b : (high s x u).card + (low s x u).card = s.card :=
      card_filter_add_card_filter_not (s := s) (fun σ => value σ x > value σ u)
    rw [← card_pos]; omega
  change avg s g = (Prob.reciprocal 30).combine _ _
  rw [← show avg (low s x u) g = (Prob.reciprocal 15).combine (avg (high (low s x u) x w) g)
    (avg (low (low s x u) x w) g) from avg_one q
    (fun σ => value σ x > value σ w) 15 (by decide) e.middle g]
  exact avg_one e.exists_rank (fun σ => value σ x > value σ u) 30 (by decide) e.guard g

variable {p : Prog} {h : Log} (D : Frame p h)

theorem t_eval (g : Statistic) :
    avg (onT D) g = (Prob.reciprocal 30).combine
      (avg (high (onT D) D.x D.t) g) (avg (low (onT D) D.x D.t) g) :=
  avg_one (both D).1 (fun σ => value σ D.x > value σ D.t) 30 (by decide) (guardT_count D) g

theorem observations {s : Sample} (hs : s.Nonempty)
    (Q : Word → Prop) [DecidablePred Q] (eq : s = choose D Q) :
    witness D Q := by
  obtain ⟨σ,hσ⟩ := hs
  rw [eq,choose,mem_filter] at hσ
  have ht := ((onU_mem D σ).mp hσ.1).1
  have mem := ((mem_pool (singleton_family D.x) D.held.absent _).mp (projected_mem D ht)).2
  exact ⟨partnerWord D σ,mem_filter.mpr
    ⟨((mem_pool D.held.held D.held.partner _).mp mem).2,hσ.2⟩⟩

theorem slots {s : Sample} {w : ℕ} (hs : s.Nonempty)
    (Q : Word → Prop) [DecidablePred Q] (eq : s = choose D Q)
    (takeT : Bool)
    (maximal : ∀ σ ∈ s, Higher (value σ) D.x (block D takeT) ↔ value σ D.x > value σ w) :
    Slots s D.x D.u w := by
  have ok := observations D hs Q eq
  subst s
  refine ⟨hs,guardU_count D Q ok,?_⟩
  have k : high (low (choose D Q) D.x D.u) D.x w = intermediate D Q takeT := by
    ext σ
    rw [high,intermediate,mem_filter,mem_filter]
    exact and_congr_right fun ht => (maximal σ (mem_filter.mp ht).1).symm
  rw [k]
  exact intermediate_count D Q ok takeT

theorem all_u : onU D = choose D (fun _ => True) := by simp [choose]

variable {i : Inventory31} {z : Staged} {v : Val}
  (e : Executes i.make v h z) (u : Prepared z h) (seen : Seen 31 p h)

theorem held_top (σ : Ranks 31) (ht : σ ∈ paths 31 p h) :
    Higher (value σ) z.x (u.frame seen).TL ↔ value σ z.x > value σ z.held.win.root := by
  have a := u.held_part
  have cover : Covers h z.held.win.root z.held.keys := by
    refine ⟨List.mem_append_left _ List.mem_cons_self,?_⟩
    intro j hj
    apply weaken (h := withinSide (tag z.held.keys) h) _ (fun _ he => (List.mem_filter.mp he).1)
    rcases List.mem_append.mp hj with m|m
    · exact a.first.cover.dominates _ m
    · exact .trans a.larger (a.second.cover.dominates _ m)
  exact cover.higher ht z.x

theorem higher_ready (σ : Ranks 31) (ht : σ ∈ paths 31 p h) :
    Higher (value σ) z.x (u.frame seen).v ↔
      value σ z.x > value σ z.ready.first.root ∧ value σ z.x > value σ z.ready.other.root := by
  have a : REdges h z.ready := u.ready_part.sub (fun _ he => (List.mem_filter.mp he).1)
  change Higher _ _ (z.ready.first.keys ++ z.ready.other.keys) ↔ _
  rw [higher_append,a.l.cover.higher ht,a.r.cover.higher ht]

def opened (z : Staged) (w : Block) :=
  if kind w = 2 then z.held.win.root else w.root

theorem slots_open {s : Sample} {w : Block} (hs : s.Nonempty)
    (Q : Word → Prop) [DecidablePred Q] (eq : s = choose (u.frame seen) Q)
    (maximal : ∀ σ ∈ s, Higher (value σ) z.x (u.frame seen).v ↔ value σ z.x > value σ w.root) :
    Slots s z.x z.ready.root (opened z w) := by
  by_cases m : kind w = 2
  · rw [opened,ite_eq_left m]
    apply slots (u.frame seen) hs Q eq true
    intro σ hσ
    rw [eq] at hσ
    exact held_top u seen σ ((onU_mem _ _).mp (mem_filter.mp hσ).1).1
  · rw [opened,ite_eq_right m]
    exact slots (u.frame seen) hs Q eq false maximal

theorem skipped :
    Slots (onU (u.frame seen)) z.x z.ready.root z.held.win.root := by
  let d := u.frame seen
  apply slots d (both d).2 (fun _ => True) (all_u d) true
  intro σ hσ
  exact held_top u seen σ ((onU_mem d _).mp hσ).1

theorem known (dir : z.ready.known) :
    Slots (onU (u.frame seen)) z.x z.ready.root (opened z z.ready.first) := by
  let d := u.frame seen
  apply slots_open u seen (both d).2 (fun _ => True) (all_u d)
  intro σ hσ
  have ht := ((onU_mem d _).mp hσ).1
  rw [higher_ready u seen σ ht]
  have cmp : Above h z.ready.first.root z.ready.other.root :=
    weaken (u.ready_part.dir dir) (fun _ he => (List.mem_filter.mp he).1)
  have pre := (mem_paths σ).mp ht
  have c := Adaptive.Above.le cmp ((replay pre (value σ)).mp pre)
  exact ⟨And.left,fun t => ⟨t,lt_of_le_of_lt c t⟩⟩

include e in
theorem unknown (lost : z.ready.known = false) :
    let s := onU (u.frame seen)
    Slots (selectL z s) z.x z.ready.root (opened z z.ready.first) ∧
    Slots (selectR z s) z.x z.ready.root (opened z z.ready.other) := by
  let s := onU (u.frame seen)
  have a : 2 * (selectR z s).card = s.card := fair_ready e u seen lost
  have b : (selectL z s).card + (selectR z s).card = s.card :=
    card_filter_add_card_filter_not (s := s) (leftTest z)
  have c : 0 < s.card := card_pos.mpr (both _).2
  have l : (selectL z s).Nonempty := card_pos.mp (by omega)
  have r : (selectR z s).Nonempty := card_pos.mp (by omega)
  constructor
  · apply slots_open u seen l _ (left_eq u seen)
    intro σ hσ
    obtain ⟨j,t⟩ := mem_filter.mp hσ
    rw [higher_ready u seen σ ((onU_mem _ _).mp j).1]
    exact ⟨And.left,fun x => ⟨x,lt_trans t x⟩⟩
  · apply slots_open u seen r _ (right_eq u seen)
    intro σ hσ
    obtain ⟨j,t⟩ := mem_filter.mp hσ
    rw [higher_ready u seen σ ((onU_mem _ _).mp j).1]
    exact ⟨And.right,fun x => ⟨lt_of_le_of_lt (le_of_not_gt t) x,x⟩⟩

end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.t_eval
#print axioms HeapBounds.HeldVisit.Posterior.Slots.eval
#print axioms HeapBounds.HeldVisit.Posterior.skipped
#print axioms HeapBounds.HeldVisit.Posterior.known
#print axioms HeapBounds.HeldVisit.Posterior.unknown
