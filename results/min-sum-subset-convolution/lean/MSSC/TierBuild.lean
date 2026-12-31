import MSSC.TierPlan

/-! Turn a split layout into a list of quota plans. The order list,
including repetitions, fixes the order and multiplicity of the cells. -/
namespace MSSC.Covering.Tier
open Mixed Quota

variable {n : Nat}

/-- The executable donor test on the selected first-operand slices. -/
def checkLayer (checks : List (Part n)) (E : Index n) : Bool :=
  checks.all fun p => decide (p.positions.countP (bitsOf E) = p.quota)

theorem checkLayer_iff (checks : List (Part n)) (E : Index n) :
    checkLayer checks E = true ↔ Layer checks E := by
  simp only [checkLayer,List.all_eq_true,decide_eq_true_eq,Layer]

/-- Retain the supplied linear masks and replace their validity predicate. -/
def withChecks (D : MapSpec n) (checks : List (Part n)) : MapSpec n :=
  { D with valid := checkLayer checks }

structure Selection (n : Nat) where
  pick : List (Part n) → List (Part n)
  sub : ∀ ps, ∀ p ∈ pick ps, p ∈ ps

def Selection.filter (keep : Part n → Bool) : Selection n :=
  ⟨List.filter keep,fun _ _ h => (List.mem_filter.mp h).1⟩

def Selection.prefix (k : Nat) : Selection n :=
  ⟨List.take k,fun _ _ h => List.mem_of_mem_take h⟩

namespace Plan

variable (r : Roles) (B : Shape) (p : List Nat) (hp : (List.range n).Perm p)
  (len : B.flatten.length = n) (D : MapSpec n)

def ofSelection (sel : Selection n) : Plan n where
  r := r
  B := B
  order := p
  D := withChecks D (sel.pick (slices (first r) n B p))
  checks := sel.pick (slices (first r) n B p)
  hp := hp
  len := len
  sub := sel.sub _
  valid := checkLayer_iff _

def build (keep : Part n → Bool) : Plan n :=
  ofSelection r B p hp len D (.filter keep)

def ofPrefix (k : Nat) : Plan n :=
  ofSelection r B p hp len D (.prefix k)

theorem build_checks (keep : Part n → Bool) :
    (build r B p hp len D keep).checks = (slices (first r) n B p).filter keep := rfl

theorem ofPrefix_checks (k : Nat) :
    (ofPrefix r B p hp len D k).checks = (slices (first r) n B p).take k := rfl

end Plan

variable {q : List Tint} (r : Roles) (layout : Layout q) (len : q.length = n)
  (D : List Nat → MapSpec n) (sel : List Nat → Selection n)

/-- Each order may carry its own masks and slice selection. -/
def plans : List (Plan n) :=
  let size := layout.profile.length_eq.symm.trans len
  layout.family.orders.attach.map fun p =>
    Plan.ofSelection r layout.shape p.val
      (by rw [←size]; exact layout.family.valid _ p.property) size (D p.val) (sel p.val)

theorem plans_orders :
    (plans r layout len D sel).map Plan.order = layout.family.orders := by
  rw [plans,List.map_map]
  exact List.attach_map_subtype_val _

theorem plans_cuts :
    (plans r layout len D sel).map Plan.cuts = cells n layout := by
  rw [plans,List.map_map]
  exact List.attach_map_val (l:=layout.family.orders) (f:=splitCuts n layout.shape)

theorem plans_length :
    (plans r layout len D sel).length = layout.family.orders.length := by
  rw [← List.length_map (f:=Plan.order),plans_orders]

end MSSC.Covering.Tier
