import HeapBounds.PartnerBottom

/-!
# Guarded posterior and the exposed direction

A surviving first key has become the highest of the previous thirty.
Exposure of a triple does not disturb either of the two upper slots for
the second insertion. After the guard is lost, projecting onto the open
side recovers a fresh insertion into fourteen.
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

abbrev sides (w b : Block) (z : Ready) :=
  (w.keys ++ b.keys) ++ (z.first.keys ++ z.other.keys)

def conditions (w b : Block) (z : Ready) : Condition :=
  fun v => L14 w b true v ∧ L14 z.first z.other z.known v

def prior (w b : Block) (z : Ready) : Condition :=
  fun v => Higher v z.root (sides w b z) ∧ conditions w b z v

def surviving (x : ℕ) (w b : Block) (z : Ready) : Condition :=
  fun v => Higher v x (z.root :: sides w b z) ∧ prior w b z v

def Guard (s : Sample) (x y : ℕ) (w b : Block) (z : Ready) :=
  Draw s (y :: x :: z.root :: sides w b z) (surviving x w b z)

def exposed (w : Block) (a b : Triple) : Block := ⟨w.root,a,b,true,w.comparisons⟩

variable {s t : Sample} {x y : ℕ} {w b : Block} {z : Ready} {i j : Triple}

theorem localSides (w b : Block) (z : Ready) : LocalTo (sides w b z) (conditions w b z) :=
  (local14 _ _ _).both (local14 _ _ _)

theorem localPrior (w b : Block) (z : Ready) :
    LocalTo (z.root :: sides w b z) (prior w b z) := (localSides _ _ _).top _

theorem Scene.guard (a : Scene s x y w b z) : Guard (high s x z.root) x y w b z := by
  unfold Scene at a
  apply (a.win (x:=x) (y:=z.root) (List.mem_cons_of_mem _ List.mem_cons_self)
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).convert .rfl
  intro v
  change prior w b z v ∧ v x > v z.root ↔ Higher v x (z.root :: sides w b z) ∧ prior w b z v
  exact ⟨fun h => ⟨(larger h.1.1).mpr h.2,h.1⟩,fun h => ⟨h.2,(larger h.2.1).mp h.1⟩⟩

theorem high_perm {l r : Word} {v : Val} {k : ℕ} (p : l.Perm r) :
    Higher v k l ↔ Higher v k r :=
  ⟨fun u _ h => u _ (p.mem_iff.mpr h),fun u _ h => u _ (p.mem_iff.mp h)⟩

namespace Guard

theorem ok (a : Guard s x y w b z) {σ : Ranks 31} (hs : σ ∈ s) :
    value σ x > value σ z.root ∧ value σ z.root > value σ w.root ∧
      L7 w (value σ) := by
  have h := Draw.holds a hs
  exact ⟨h.1 _ List.mem_cons_self,h.2.1 _
    (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)),h.2.2.1.1.1⟩

theorem slice (a : Guard s x y w b z) : Draw s (below7 w) (six w) := by
  have h := Draw.discard a ((localPrior _ _ _).top x)
  have q := (h.remove (localPrior _ _ _)).remove (localSides _ _ _)
  exact slice7 (b:=b) (q.proj (local14 _ _ _) (local14 _ _ _)).1

theorem choose (a : Guard s x y w b z) (c : Picks s w t i j) :
    Guard t x y (exposed w i j) b z := by
  have p : (below7 w).Sublist (y :: x :: z.root :: sides w b z) := by
    have q : (below7 w).Sublist w.keys := List.sublist_cons_of_sublist _ (.refl _)
    have n := (q.trans (List.sublist_append_left _ b.keys)).trans
      (List.sublist_append_left _ (z.first.keys ++ z.other.keys))
    exact List.sublist_cons_of_sublist _ (List.sublist_cons_of_sublist _
      (List.sublist_cons_of_sublist _ n))
  have m := c.condition p a (fun _ h => h.2.2.1.1.1.2)
  have e : (sides w b z).Perm (sides (exposed w i j) b z) :=
    ((c.perm.cons w.root).append_right _).append_right _
  apply m.convert (((e.cons _).cons _).cons _)
  intro v
  unfold surviving prior conditions
  rw [high_perm (e.cons z.root),high_perm e]
  have j' : L7 w v ∧ L6 i j true v ↔ L7 (exposed w i j) v := by
    change (Higher v w.root (below7 w) ∧ six w v) ∧ L6 i j true v ↔
      Higher v w.root (i.keys ++ j.keys) ∧ L6 i j true v
    rw [high_perm c.perm]
    exact ⟨fun r => ⟨r.1.1,r.2⟩,fun r => ⟨⟨r.1,c.old r.2⟩,r.2⟩⟩
  unfold L14
  rw [← j']
  change _ ↔ _ ∧ _ ∧ (((_ ∧ _) ∧ _) ∧ (true → v w.root > v b.root)) ∧ _
  tauto

theorem slots (a : Guard s x y w b z) :
    31 * (high s y x).card = s.card ∧
    30 * (high (low s y x) y z.root).card = (low s y x).card ∧
    Draw (low (low s y x) y z.root) (y :: (w.keys ++ b.keys)) (L14 w b true) := by
  have q := localPrior w b z
  have t := Draw.under a q
  exact ⟨Draw.chance a (q.top _) (fun _ h => h.1),t.chance q (fun _ h => h.1),
    ((t.under (localSides w b z)).proj ((local14 _ _ _).free _) (local14 _ _ _)).1⟩

theorem strict (a : Guard s x y w b z) {σ : Ranks 31}
    (hs : σ ∈ low (low s y x) y z.root) : value σ z.root > value σ y := by
  have ne : y ≠ z.root := fun e => (List.nodup_cons.mp (Draw.unique a)).1
    (by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have d := Draw.distinct a (mem_filter.mp (mem_filter.mp hs).1).1 List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)) ne
  exact lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hs).2) d

end Guard
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Guard.choose
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Guard.slots
