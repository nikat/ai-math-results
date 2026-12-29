import HeapBounds.GuardUpper

/-!
# Second-key projections on the upper U branch

This is the posterior law with a type B guard. Conditioning on any
internal observation of the ready side is allowed. In particular the
orientation and the choice of the open group may use that observation.
-/
namespace HeapBounds.HeldVisit.Posterior.UpperU
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open scoped Classical
noncomputable section

variable {p : Prog} {h : Log} (D : Frame p h)
    (Q : Word → Prop) [DecidablePred Q] (ok : witness D Q)

def upperWords := above D.x D.u (clip D Q ok).full
def lowerWords := below D.u (clip D Q ok).old

theorem sub : upperWords D Q ok ⊆ D.held.full :=
  fun _ h => ((full_mem D Q ok).mp (mem_filter.mp (mem_filter.mp h).1).1).1

theorem pop : residual (upperWords D Q ok) D.x = lowerWords D Q ok :=
  View.remove_above (clip D Q ok).absent D.u

theorem second : residual (lowerWords D Q ok) D.u = pool D.T (clip D Q ok).V := by
  let c := clip D Q ok
  have side := head_of_pure_top c.partner c.topU c.existsU
  change residual (below c.u (pool c.T c.U)) c.u = pool c.T (residual c.U c.u)
  rw [View.remove_below,residual_right c.held c.partner c.u side]

theorem fresh : Absent D.y 30 (upperWords D Q ok) := fun _ h => fresh_y D _ (sub D Q ok h)

theorem secondFresh : Absent D.y 29 (lowerWords D Q ok) :=
  fun w h => (family_residual (fresh D Q ok) D.x) w (by rw [pop]; exact h)

theorem clippedFresh : Absent D.y 14 (clip D Q ok).V := by
  have trim : Absent D.y 15 (clip D Q ok).U :=
    fun _ h => D.absentU _ (mem_filter.mp h).1
  exact family_residual trim D.u

def fullView : View (guardU D Q) (addKey D.y (upperWords D Q ok)) := by
  rw [guardU_eq D Q ok]
  exact projected_law D _ (sub D Q ok)

def lowerView : View (low (guardU D Q) D.y D.x) (addKey D.y (lowerWords D Q ok)) := by
  rw [← pop]
  exact (fullView D Q ok).precedes (fresh D Q ok) (View.below_top _ _)

theorem low_eq : low (low (guardU D Q) D.y D.x) D.y D.u = low (guardU D Q) D.y D.u := by
  ext σ
  simp only [low,mem_filter,guardU]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a =>
    ⟨⟨a.1,by have h := a.1.2; have f := a.2; omega⟩,a.2⟩⟩

def tailView : View (low (guardU D Q) D.y D.u) (addKey D.y (pool D.T (clip D Q ok).V)) := by
  rw [← low_eq,← second]
  exact (lowerView D Q ok).precedes (secondFresh D Q ok) (View.below_top _ _)

include ok in
theorem retained : 31 * (high (guardU D Q) D.y D.u).card = 2 * (guardU D Q).card := by
  have a := (fullView D Q ok).chance (fresh D Q ok) (View.below_top _ _)
  have b := (lowerView D Q ok).chance (secondFresh D Q ok) (View.below_top _ _)
  have split (s : Sample) (x y) : (high s x y).card + (low s x y).card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun σ => value σ x > value σ y)
  have u := split (guardU D Q) D.y D.u
  have v := split (guardU D Q) D.y D.x
  have w := split (low (guardU D Q) D.y D.x) D.y D.u
  rw [low_eq] at w
  omega

def openT : View (low (guardU D Q) D.y D.u) (addKey D.y D.T) :=
  (tailView D Q ok).focus D.held.held (family_residual (clip D Q ok).partner D.u)
    D.absentT (clippedFresh D Q ok)

def openV : View (low (guardU D Q) D.y D.u) (addKey D.y (clip D Q ok).V) := by
  let c := clip D Q ok
  have t : Family D.s true 14 D.T := D.held.held
  have j : Family D.s false 14 c.V := family_residual c.partner D.u
  let u := (tailView D Q ok).transport (congrArg (addKey D.y) (pool_flip t j))
  exact u.focus (show Family (opposite D.s) true 14 c.V from opposite_family j)
    (show Family (opposite D.s) false 14 D.T from opposite_family t)
    (clippedFresh D Q ok) D.absentT

include ok in
theorem middleT :
    let s := low (guardU D Q) D.y D.u
    15 * (high s D.y D.t).card = s.card :=
  (openT D Q ok).chance D.absentT D.maxT

include ok in
theorem middleV :
    let s := low (guardU D Q) D.y D.u
    15 * (s.filter (fun σ => Higher (value σ) D.y D.v)).card = s.card := by
  refine (openV D Q ok).free_chance (clippedFresh D Q ok) ?_
  intro w hw
  have m : D.u :: w ∈ D.U := (mem_filter.mp ((mem_residual _ _ _).mp hw)).1
  exact ((mem_orders _).mp m).1.cons_inv

def lowT : View (low (low (guardU D Q) D.y D.u) D.y D.t) (addKey D.y D.A) := by
  let u := ((openT D Q ok).precedes D.absentT D.maxT).transport
    (congrArg (addKey D.y) D.held_residual)
  exact u.focus D.held.first D.held.second (freshA D) (freshB D)

structure Frequencies (s : Sample) (x y u r : ℕ) : Prop where
  survival : 31 * (high (high s x u) y u).card = 2 * (high s x u).card
  restores : 15 * (high (low (high s x u) y u) y r).card = (low (high s x u) y u).card

variable {s : Sample}

theorem openedT (hs : s.Nonempty) (eq : s = choose D Q) :
    Frequencies s D.x D.y D.u D.t := by
  have n := observations D hs Q eq
  rw [eq]
  exact ⟨retained D Q n,middleT D Q n⟩

theorem openedV {w : ℕ} (hs : s.Nonempty) (eq : s = choose D Q)
    (max : ∀ σ ∈ s, Higher (value σ) D.y D.v ↔ value σ D.y > value σ w) :
    Frequencies s D.x D.y D.u w := by
  have n := observations D hs Q eq
  subst s
  refine ⟨retained D Q n,?_⟩
  have e : high (low (guardU D Q) D.y D.u) D.y w =
      (low (guardU D Q) D.y D.u).filter (fun σ => Higher (value σ) D.y D.v) :=
    filter_congr fun σ h => (max σ (mem_filter.mp (mem_filter.mp h).1).1).symm
  change 15 * (high (low (guardU D Q) D.y D.u) D.y w).card = _
  rw [e]
  exact middleV D Q n

variable {i : Inventory31} {z : Staged} {v : Val}
  (e : Executes i.make v h z) (u : Prepared z h) (seen : Seen 31 p h)

theorem max_iff (σ : Ranks 31) (ht : σ ∈ paths 31 p h) :
    Higher (value σ) z.y (u.frame seen).v ↔
      value σ z.y > value σ z.ready.first.root ∧ value σ z.y > value σ z.ready.other.root := by
  have a : REdges h z.ready := u.ready_part.sub (fun _ he => (List.mem_filter.mp he).1)
  change Higher _ _ (z.ready.first.keys ++ z.ready.other.keys) ↔ _
  rw [higher_append,a.l.cover.higher ht,a.r.cover.higher ht]

theorem selected {w : Block} (hs : s.Nonempty) (eq : s = choose (u.frame seen) Q)
    (max : ∀ σ ∈ s, Higher (value σ) z.y (u.frame seen).v ↔ value σ z.y > value σ w.root) :
    Frequencies s z.x z.y z.ready.root (opened z w) := by
  by_cases m : kind w = 2
  · rw [opened,ite_eq_left m]
    exact openedT (u.frame seen) Q hs eq
  · rw [opened,ite_eq_right m]
    exact openedV (u.frame seen) Q hs eq max

theorem skip :
    Frequencies (onU (u.frame seen)) z.x z.y z.ready.root z.held.win.root :=
  openedT _ (fun _ => True) (both _).2 (all_u _)

theorem directed (dir : z.ready.known) :
    Frequencies (onU (u.frame seen)) z.x z.y z.ready.root (opened z z.ready.first) := by
  let d := u.frame seen
  apply selected (fun _ => True) u seen (both d).2 (all_u d)
  intro σ hσ
  have ht := ((onU_mem d _).mp hσ).1
  rw [max_iff u seen σ ht]
  have cmp : Above h z.ready.first.root z.ready.other.root :=
    weaken (u.ready_part.dir dir) (fun _ he => (List.mem_filter.mp he).1)
  have pre := (mem_paths σ).mp ht
  have c := Adaptive.Above.le cmp ((replay pre (value σ)).mp pre)
  exact ⟨And.left,fun t => ⟨t,lt_of_le_of_lt c t⟩⟩

include e in
theorem undirected (lost : z.ready.known = false) :
    let t := onU (u.frame seen)
    Frequencies (selectL z t) z.x z.y z.ready.root (opened z z.ready.first) ∧
    Frequencies (selectR z t) z.x z.y z.ready.root (opened z z.ready.other) := by
  obtain ⟨l,r⟩ := unknown e u seen lost
  constructor
  · apply selected _ u seen l.exists_rank (left_eq u seen)
    intro σ hσ
    obtain ⟨j,t⟩ := mem_filter.mp hσ
    rw [max_iff u seen σ ((onU_mem _ _).mp j).1]
    exact ⟨And.left,fun x => ⟨x,lt_trans t x⟩⟩
  · apply selected _ u seen r.exists_rank (right_eq u seen)
    intro σ hσ
    obtain ⟨j,t⟩ := mem_filter.mp hσ
    rw [max_iff u seen σ ((onU_mem _ _).mp j).1]
    exact ⟨And.right,fun x => ⟨lt_of_le_of_lt (le_of_not_gt t) x,x⟩⟩

end
end HeapBounds.HeldVisit.Posterior.UpperU
#print axioms HeapBounds.HeldVisit.Posterior.UpperU.lowT
#print axioms HeapBounds.HeldVisit.Posterior.UpperU.skip
#print axioms HeapBounds.HeldVisit.Posterior.UpperU.directed
#print axioms HeapBounds.HeldVisit.Posterior.UpperU.undirected
