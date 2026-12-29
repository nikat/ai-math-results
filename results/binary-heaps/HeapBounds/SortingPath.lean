import HeapBounds.UpperConcrete

/-! Reading an intermediate physical result. The number of tests
before that result and its labels are independent of what the
continuation will do. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 500000
set_option maxRecDepth 12000
set_option Elab.async false


variable {α β : Type}
abbrev Chain (α : Type) := (α → Prog) → Prog

def Path (v : Val) (F : Chain α) : Prop :=
  ∃ z : α, ∃ m : ℕ, ∀ w : α → Prog,
    (F w).cost v = m + (w z).cost v ∧ (F w).run v = (w z).run v

namespace Path
variable {v : Val} {F G : Chain α}

theorem stop (v : Val) (z : α) : Path v (fun w => w z) :=
  ⟨z,0,fun _ => ⟨(zero_add _).symm,rfl⟩⟩

theorem ask (x y : ℕ) (u : Path v F) (d : Path v G) :
    Path v (fun w => greater x y (F w) (G w)) := by
  by_cases h : v x > v y
  · obtain ⟨z,m,e⟩ := u
    refine ⟨z,1+m,fun w => ?_⟩
    simp only [greater_run,greater_cost,ite_eq_left h,(e w).1,(e w).2,add_assoc,and_self]
  · obtain ⟨z,m,e⟩ := d
    refine ⟨z,1+m,fun w => ?_⟩
    simp only [greater_run,greater_cost,ite_eq_right h,(e w).1,(e w).2,add_assoc,and_self]

theorem bind {X : β → Chain α} {K : Chain β} (a : Path v K) (b : ∀ z, Path v (X z)) :
    Path v (fun w => K (fun z => X z w)) := by
  obtain ⟨t,m,e⟩ := a
  obtain ⟨s,k,d⟩ := b t
  refine ⟨s,m+k,fun w => ?_⟩
  rw [(e _).1,(e _).2,(d w).1,(d w).2,add_assoc]
  exact ⟨rfl,rfl⟩

def output (h : Path v F) : α := h.choose
def length (h : Path v F) : ℕ := h.choose_spec.choose

theorem cost (h : Path v F) (w : α → Prog) :
    (F w).cost v = h.length + (w h.output).cost v := (h.choose_spec.choose_spec w).1

theorem run (h : Path v F) (w : α → Prog) :
    (F w).run v = (w h.output).run v := (h.choose_spec.choose_spec w).2

end Path

variable {n v c p : ℕ} {a : Level n v c p} {m : Device a}
variable (r : Val) (α : Type)
def Calls (f : (α → Prog) → β → Prog) := ∀ t, Path r (fun w => f w t)

structure Device.Paths (b : m.Program) : Prop where
  fill : ∀ i x y k (u : (α → Prog) → m.l.Raise) (w : (α → Prog) → m.l.Settle),
    Calls r α u → Calls r α w → Path r (fun h => b.fill i x y k (u h) (w h))
  plain : ∀ i x y k (u : (α → Prog) → m.l.Settle) (w : (α → Prog) → m.Out → Prog),
    Calls r α u → Calls r α w → Path r (fun h => b.plain i x y k (u h) (w h))
  refill : ∀ i x y k (u : (α → Prog) → m.G → Prog) (w : (α → Prog) → m.l.Settle),
    Calls r α u → Calls r α w → Path r (fun h => b.refill i x y k (u h) (w h))

theorem Base.paths : model.Paths r α driver := by
  constructor
  · intro i x y k u w up down
    exact Path.ask _ _ (up _) (down _)
  · intro i x y k u w up down
    cases i
    · exact Path.ask _ _
        (Path.ask _ _ (Path.ask _ _ (up _) (down _)) (down _))
        (Path.ask _ _ (Path.ask _ _ (up _) (down _)) (down _))
    · exact Path.ask _ _ (Path.ask _ _ (up _) (down _)) (down _)
  · intro i x y k u w up down
    exact Path.ask _ _ (up _) (down _)

end
end HeapBounds.Upper
