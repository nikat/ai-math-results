import HeapBounds.PosteriorMix

/-! The label above an open group remains present in the surrounding
context. Dominance and comparison outcomes persist when the group
changes internally. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


namespace Ctx
open Forest

def Over (c : Ctx) (x : ℕ) : Prop :=
  ∀ t : Forest, x ∈ (c.plug t).keys ∧ ∀ v, (c.plug t).holds v → Higher v x t.keys

def Ahead (c : Ctx) (x y : ℕ) : Prop :=
  ∀ t : Forest, x ∈ (c.plug t).keys ∧ y ∈ (c.plug t).keys ∧
    ∀ v, (c.plug t).holds v → v x > v y

variable {c : Ctx} {x y : ℕ}

theorem over (c : Ctx) (x : ℕ) : (c.above x).Over x :=
  fun t => ⟨c.subset (.top x t) List.mem_cons_self,fun _ h => (c.inside (t:=.top x t) h).1⟩

theorem Over.above (h : c.Over x) (y : ℕ) : (c.above y).Over x :=
  fun t => ⟨(h (.top y t)).1,fun _ u _ i => (h (.top y t)).2 _ u _ (List.mem_cons_of_mem _ i)⟩

theorem Over.fst (h : c.Over x) (b : Forest) : (c.fst b).Over x :=
  fun t => ⟨(h (.pair t b)).1,fun _ u _ i => (h (.pair t b)).2 _ u _ (List.mem_append_left _ i)⟩

theorem Over.snd (h : c.Over x) (b : Forest) : (c.snd b).Over x :=
  fun t => ⟨(h (.pair b t)).1,fun _ u _ i => (h (.pair b t)).2 _ u _ (List.mem_append_right _ i)⟩

theorem Over.ahead (h : c.Over x) (y : ℕ) : (c.above y).Ahead x y :=
  fun t => ⟨(h (.top y t)).1,(c.over y t).1,fun _ u => (h (.top y t)).2 _ u _ List.mem_cons_self⟩

theorem Ahead.above (h : c.Ahead x y) (z : ℕ) : (c.above z).Ahead x y := fun t => h (.top z t)

theorem Ahead.fst (h : c.Ahead x y) (b : Forest) : (c.fst b).Ahead x y :=
  fun t => h (.pair t b)

theorem Ahead.snd (h : c.Ahead x y) (b : Forest) : (c.snd b).Ahead x y :=
  fun t => h (.pair b t)

theorem Ahead.over (h : c.Ahead x y) (u : c.Over y) : c.Over x :=
  fun t => ⟨(h t).1,fun _ e _ i => lt_trans ((u t).2 _ e _ i) ((h t).2.2 _ e)⟩

theorem Ahead.yes (h : c.Ahead x y) {d : Target} {t : Forest} {p : Prog} {a : ℝ}
    (z : d.Paid (c.plug t) p a) (q : Prog) : d.Paid (c.plug t) (greater x y p q) (a+1) :=
  z.gt (h t).1 (h t).2.1 (h t).2.2 q

theorem Ahead.no (h : c.Ahead x y) {d : Target} {t : Forest} {q : Prog} {a : ℝ}
    (z : d.Paid (c.plug t) q a) (p : Prog) : d.Paid (c.plug t) (greater y x p q) (a+1) :=
  z.le (h t).2.1 (h t).1 (h t).2.2 p

end Ctx

namespace Forest
def single (x : ℕ) := top x empty
def insert (x : ℕ) (a : Forest) := pair (single x) a

theorem afterWin (x y : ℕ) (a : Forest) :
    Same (win x y empty a) (top x (top y a)) := (left_empty _).lift (.above .hole x)

theorem afterLoss (x y : ℕ) (a : Forest) :
    Same (win y x a empty) (top y (insert x a)) := (comm _ _).lift (.above .hole y)

theorem insert_pair (x : ℕ) (a b : Forest) :
    Same (insert x (a.pair b)) ((insert x a).pair b) := (assoc _ _ _).symm

end Forest

namespace Target
open Forest

theorem slots {n : ℕ} {c : Ctx} {x y : ℕ} {t : Forest} {p : Prog} {d : Target} {a b : ℝ}
    (eq : t.size + 2 = n)
    (h : d.Paid (c.plug (.top x (.top y t))) p a)
    (k : d.Paid (c.plug (.top y (insert x t))) p b) :
    d.Paid (c.plug (insert x (.top y t))) p ((Prob.reciprocal n).combine a b) := by
  apply split (Prob.reciprocal n) _ (h.convert ((afterWin x y t).symm.lift c))
    (k.convert ((afterLoss x y t).symm.lift c))
  rw [← eq]
  simp only [Prob.reciprocal,size_empty]
  push_cast
  congr 1 <;> ring

end Target

end
end HeapBounds.Upper
