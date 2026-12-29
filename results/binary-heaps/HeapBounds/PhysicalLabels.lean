import HeapBounds.UpperConcrete
import HeapBounds.PartnerPhysical
import HeapBounds.SortingRoute

/-! Recover original positions from a marked heap. The untouched
label in a pending triple is kept apart from the two tested labels.
The four upper marks store their full physical orientations. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


abbrev l := thirtyOneLabels.l
def fst : Heap → Heap
  | .node _ _ a _ => a
  | t => t

def snd : Heap → Heap
  | .node _ _ _ b => b
  | t => t

variable (ρ : ℕ → ℕ)

def base (t : Heap) : Base.model.l.Group :=
  (ρ t.root, match t with
    | .node _ .D a b => .inl (ρ a.root,ρ b.root)
    | _ => .inr (ρ (fst t).root,ρ (snd t).root))

def block (t : Heap) : sevenLabels.l.Group :=
  (ρ t.root, match t with
    | .node _ .D a b => Base.model.direct (by decide) (base ρ a) (base ρ b)
    | .node _ .Q a b => Base.model.fresh (by decide)
        (.inr (ρ a.root,ρ (fst a).root,ρ (snd a).root)) (base ρ b)
    | _ => Base.model.fresh (by decide) (.inl (base ρ (fst t))) (base ρ (snd t)))

def side (t : Heap) : fifteenLabels.l.Group :=
  (ρ t.root, match t with
    | .node _ .D a b => sevenLabels.direct (by decide) (block ρ a) (block ρ b)
    | _ => sevenLabels.fresh (by decide) (.inl (block ρ (fst t))) (block ρ (snd t)))

def gate (t : Heap) : fifteenLabels.l.K :=
  Layout.Fork.dir (block ρ (fst t)).2 (block ρ (snd t))

def group (t : Heap) : l.Group :=
  (ρ t.root, match t with
    | .node _ .D a b => fifteenLabels.direct (by decide) (side ρ a) (side ρ b)
    | .node _ .E0 a b => .inl (ρ a.root,Layout.Fork.e0 (ρ (fst a).root) (gate ρ a) (side ρ b))
    | .node _ .E1 a b => .inl (ρ a.root,Layout.Fork.e1 (ρ (fst a).root) (gate ρ a) (side ρ b))
    | _ => fifteenLabels.fresh (by decide) (.inl (side ρ (fst t))) (side ρ (snd t)))

theorem base_mark (t : Heap) : Base.model.l.mark (base ρ t).2 = read3 t := by
  cases t with
  | tip => rfl
  | node _ m _ _ => cases m <;> rfl

theorem block_mark {v : Val} {t : Heap} (h : Valid v 2 t) :
    sevenLabels.l.mark (block ρ t).2 = read7 t := by
  cases h with
  | @node a b x _ m _ _ _ _ _ =>
    cases m
    all_goals first
      | exact congrArg₂ triple.unknown (base_mark ρ a) (base_mark ρ b)
      | exact congrArg₂ triple.dir (base_mark ρ a) (base_mark ρ b)
      | exact congrArg (fun z => Sum.inr (Level.Plain.q (a:=triple) () z)) (base_mark ρ b)
  | @due x a b _ _ _ =>
    exact congrArg (fun z => Sum.inr (Level.Plain.q (a:=triple) () z)) (base_mark ρ b)

theorem side_mark {v : Val} {t : Heap} (h : Valid v 3 t) :
    fifteenLabels.l.mark (side ρ t).2 = read15 t := by
  cases h with
  | @node a b x _ m u w _ _ _ =>
    cases m
    all_goals first
      | exact congrArg₂ seven.unknown (block_mark ρ u) (block_mark ρ w)
      | exact congrArg₂ seven.dir (block_mark ρ u) (block_mark ρ w)

theorem gate_mark {v : Val} {t : Heap} (h : Valid v 3 t) :
    fifteenLabels.l.known (gate ρ t) = open15 t := by
  cases h with
  | @node a b x _ m u w _ _ _ =>
    exact congrArg₂ (Level.Directed.d (a:=seven)) (block_mark ρ u) (block_mark ρ w)

theorem group_mark {v : Val} {t : Heap} (h : Valid v 4 t) :
    l.mark (group ρ t).2 = read31 t := by
  cases h with
  | @node a b x _ m u w _ _ _ =>
    cases m
    all_goals first
      | exact congrArg₂ fifteen.unknown (side_mark ρ u) (side_mark ρ w)
      | exact congrArg₂ fifteen.dir (side_mark ρ u) (side_mark ρ w)
      | exact congrArg Sum.inl (congrArg₂ (Level.Directed.e (a:=fifteen) false)
          (gate_mark ρ u) (side_mark ρ w))
      | exact congrArg Sum.inl (congrArg₂ (Level.Directed.e (a:=fifteen) true)
          (gate_mark ρ u) (side_mark ρ w))

end
end HeapBounds.HeldVisit.Physical

#print axioms HeapBounds.HeldVisit.Physical.group_mark
