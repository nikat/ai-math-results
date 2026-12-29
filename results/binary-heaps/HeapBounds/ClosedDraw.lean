import HeapBounds.SevenChoice

/-!
# The second insertion on the closed side

The unvisited side retains fifteen labels and an arbitrary internal
condition. Only its size is relevant for the probability of the first
slot. The two projected visits retain the exact conditional laws.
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

def Window (s : Sample) (y : ℕ) (z : Ready) : Prop :=
  ∃ (l : Word) (P : Condition), l.length = 15 ∧ LocalTo l P ∧
    Draw s (y :: z.root :: ((z.first.keys ++ z.other.keys) ++ l))
      (fun v => Higher v z.root ((z.first.keys ++ z.other.keys) ++ l) ∧
        L14 z.first z.other z.known v ∧ P v)

variable {s : Sample} {y r : ℕ} {w b : Block} {z : Ready}

theorem Window.project (a : Window s y z) :
    Draw s (z.first.keys ++ z.other.keys) (L14 z.first z.other z.known) := by
  obtain ⟨l,P,_,p,m⟩ := a
  have j := (local14 z.first z.other z.known).both p
  exact (((m.discard (j.top _)).remove j).proj (local14 _ _ _) p).1

theorem Window.good (a : Window s y z) : ∀ σ ∈ s, L15 z (value σ) := by
  obtain ⟨l,P,_,p,m⟩ := a
  intro σ hs
  have j := m.holds hs
  exact ⟨fun _ h => j.1 _ (List.mem_append_left _ h),j.2.1⟩

theorem Window.ratio (a : Window s y z) :
    31 * (high s y z.root).card = s.card := by
  obtain ⟨l,P,len,p,m⟩ := a
  have j := (local14 z.first z.other z.known).both p
  have eq := m.chance (j.top _) (fun _ h => h.1)
  rw [List.length_append,len] at eq
  exact eq

theorem Window.over (a : Window s y z) :
    Draw (high s y z.root) (z.first.keys ++ z.other.keys) (L14 z.first z.other z.known) := by
  obtain ⟨l,P,_,p,m⟩ := a
  have j := (local14 z.first z.other z.known).both p
  exact (((m.over (j.top _) (fun _ h => h.1)).remove j).proj (local14 _ _ _) p).1

theorem Window.under (a : Window s y z) :
    Draw (low s y z.root) (y :: (z.first.keys ++ z.other.keys)) (L14 z.first z.other z.known) := by
  obtain ⟨l,P,_,p,m⟩ := a
  have j := (local14 z.first z.other z.known).both p
  exact ((m.under j).proj ((local14 _ _ _).free y) p).1

theorem Window.choices (a : Window s y ⟨r,w,b,false⟩) :
    2 * (high s w.root b.root).card = s.card ∧
      Window (high s w.root b.root) y ⟨r,w,b,true⟩ ∧
      Window (low s w.root b.root) y ⟨r,b,w,true⟩ := by
  have d : Draw s (w.keys ++ b.keys) (fun v => L7 w v ∧ L7 b v) :=
    a.project.convert .rfl (by simp [L14])
  refine ⟨d.fair (local7 _) (local7 _) (fun _ h => h.1) (fun _ h => h.1) rfl,?_⟩
  obtain ⟨l,P,len,p,m⟩ := a
  have sub (i : ℕ) (h : i ∈ w.keys ++ b.keys) :
      i ∈ y :: r :: ((w.keys ++ b.keys) ++ l) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
  have i := sub w.root (List.mem_append_left _ List.mem_cons_self)
  have j := sub b.root (List.mem_append_right _ List.mem_cons_self)
  have ne : w.root ≠ b.root := (List.nodup_append.mp d.unique).2.2 _ List.mem_cons_self
    _ List.mem_cons_self
  constructor
  · refine ⟨l,P,len,p,(m.win i j).convert .rfl ?_⟩
    simp only [L14,Bool.false_eq_true,false_implies,true_implies,and_true]
    tauto
  · refine ⟨l,P,len,p,(m.below_of i j ne).convert
      (((List.perm_append_comm.append_right _).cons _).cons _) ?_⟩
    simp only [L14,Bool.false_eq_true,false_implies,true_implies,and_true,higher_append]
    tauto

theorem Window.choose (a : Window s y z)
    (q : Block → Block → Cmd Heap) (f : Price) (m : Block → Block → ℝ)
    (next : ∀ t w b, Window t y ⟨z.root,w,b,true⟩ → Means t (q w b) f (m w b)) :
    Means s (fun k => exposeReady z (fun w b => q w b k)) f
      (if z.known then m z.first z.other
        else 1 + Prob.half.combine (m z.first z.other) (m z.other z.first)) := by
  cases z with
  | mk r w b t =>
    cases t
    · obtain ⟨i,j,n⟩ := a.choices
      exact Means.branch (by decide : 0 < 2) i (next _ _ _ j) (next _ _ _ n)
    · exact next _ _ _ a

theorem slice7 (t : Draw s (w.keys ++ b.keys) (L14 w b true)) :
    Draw s (below7 w) (six w) :=
  (((t.convert .rfl (ordered7 w b)).remove
    ((local6 _ _ _).both (local7 _))).proj (local6 _ _ _) (local7 _)).1

theorem slot7 (t : Draw s (y :: (w.keys ++ b.keys)) (L14 w b true)) :
    15 * (high s y w.root).card = s.card ∧
    Draw (high s y w.root) (below7 w) (six w) ∧
    Draw (low s y w.root) (y :: below7 w) (six w) := by
  have m := t.convert .rfl (ordered7 w b)
  exact ⟨t.chance (local14 _ _ _) (fun v h => ((ordered7 w b v).mp h).1),
    slice7 (b:=b) (t.over (local14 _ _ _) (fun v h => ((ordered7 w b v).mp h).1)),
    ((m.under ((local6 _ _ _).both (local7 _))).proj
      ((local6 _ _ _).free y) (local7 _)).1⟩

theorem retain {l : Word} {P : Condition} (len : l.length = 15) (p : LocalTo l P)
    (m : Draw s (y :: z.root :: (l ++ (z.first.keys ++ z.other.keys)))
      (fun v => Higher v z.root (l ++ (z.first.keys ++ z.other.keys)) ∧
        P v ∧ L14 z.first z.other z.known v)) :
    Draw s l P ∧ Keeps s l (fun S => Window S y z) := by
  have j := p.both (local14 z.first z.other z.known)
  refine ⟨(((m.discard (j.top _)).remove j).proj p (local14 _ _ _)).1,?_⟩
  intro Q _ h
  refine ⟨l,(fun v => P v ∧ Q v),len,
    fun _ _ g => and_congr (p g) (h g),?_⟩
  have u : LocalTo (y :: z.root :: (l ++ (z.first.keys ++ z.other.keys))) Q :=
    (h.sub (List.subset_append_left _ _)).free _ |>.free _
  apply (m.test u).convert ((List.perm_append_comm.cons _).cons _)
  simp only [higher_append]
  tauto
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Window.choices
#print axioms HeapBounds.HeldVisit.Posterior.Exact.retain
