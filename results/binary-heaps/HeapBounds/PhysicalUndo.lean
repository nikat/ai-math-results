import HeapBounds.PhysicalLabels

/-! Strict descriptions of posterior orders. The reverse implication
is structural and does not assume independent comparisons. -/
namespace HeapBounds.HeldVisit.Physical
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open Posterior Posterior.Exact Truncation.Concrete Encoding Upper Upper.Realization
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false


def wait (u : Val) (x : ℕ) (a : Heap) :=
  u x > u a.root ∧ u x > u (fst a).root ∧ u (fst a).root > u (snd a).root

def directedEdge (u : Val) (a b : Heap) (m : Mark) : Prop :=
  match m with
  | .U => True
  | .D => u a.root > u b.root
  | .E0 => u a.root > u b.root ∧ u (fst a).root > u b.root
  | .E1 => u a.root > u b.root ∧ u b.root > u (fst a).root
  | .Q => False

def sharp (u : Val) : Heap → Prop
  | .tip _ => True
  | .node x m a b =>
    if m = .Q then wait u x a ∧ sharp u b ∧ u x > u b.root
    else sharp u a ∧ sharp u b ∧ u x > u a.root ∧ u x > u b.root ∧ directedEdge u a b m

inductive Core : ℕ → Heap → Prop where
  | tip (x : ℕ) : Core 0 (.tip x)
  | node {d x : ℕ} {a b : Heap} {m : Mark} :
      Core d a → Core d b → (m = .U ∨ m = .D) → Core (d+1) (.node x m a b)

theorem core3 (t : Triple) : Core 1 (.triple t) := by
  refine .node (.tip _) (.tip _) ?_
  cases t.known <;> simp

theorem core7 (t : Block) : Core 2 (.seven t) := by
  refine .node (core3 _) (core3 _) ?_
  cases t.known <;> simp

theorem core15 (t : Ready) : Core 3 (.ready t) := by
  refine .node (core7 _) (core7 _) ?_
  cases t.known <;> simp

def Pull (v : Val) (q : Cmd Heap) (P : Condition) :=
  ∃ t h, Executes q v h t ∧ ∀ u, sharp u t → P u ∧ Heard u h

variable {v : Val} {q q' : Cmd Heap} {P R : Condition} {x y : ℕ}

theorem Pull.map (e : Pull v q P) (g : ∀ u, P u → R u) : Pull v q R := by
  obtain ⟨t,h,a,b⟩ := e
  exact ⟨t,h,a,fun u s => ⟨g u (b u s).1,(b u s).2⟩⟩

theorem done (t : Heap) (g : ∀ u, sharp u t → P u) :
    Pull v (fun k => k t) P :=
  ⟨t,[],.ret _ _,fun u s => ⟨g u s,.nil _⟩⟩

theorem branch
    (a : Pull v q (fun u => P u ∧ u x > u y))
    (b : Pull v q' (fun u => P u ∧ u y > u x)) :
    Pull v (fun k => greater x y (q k) (q' k)) P := by
  by_cases win : v x > v y
  · obtain ⟨t,h,f,r⟩ := a
    refine ⟨t,_,f.gt win q',fun u s => ?_⟩
    obtain ⟨⟨i,g⟩,j⟩ := r u s
    exact ⟨i,j.gt g⟩
  · obtain ⟨t,h,f,r⟩ := b
    refine ⟨t,_,f.le win q,fun u s => ?_⟩
    obtain ⟨⟨i,g⟩,j⟩ := r u s
    exact ⟨i,j.lt g⟩

abbrev K := Return → Heap → Cmd Heap

def Exit (d : ℕ) (a : Heap) (r : Return) (z : Heap) : Prop :=
  match r with
  | .high => Core d z ∧ z.root = a.root
  | .low => True
  | .issue => d = 1

def back (a : Heap) (x : ℕ) (r : Return) (z : Heap) (u : Val) :=
  match r with
  | .high => sharp u z ∧ u x > u a.root
  | .low => sharp u z ∧ u a.root > u z.root
  | .issue => wait u a.root z

def Revert (v : Val) (d x : ℕ) (a : Heap) (k : K) (P : Condition) :=
  ∀ r z, Exit d a r z → Pull v (k r z) (fun u => back a x r z u ∧ P u)

end
end HeapBounds.HeldVisit.Physical
