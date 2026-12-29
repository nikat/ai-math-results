import HeapBounds.NavCrown

/-! Flat lists of independent groups can be reassociated and
permuted before comparison. No facts about the internal labels
are needed for this operation. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation Truncation.Concrete Truncation.Routing
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option Elab.async false

open Forest


namespace Forest

def stack : List Forest → Forest
  | [] => .empty
  | x::xs => .pair x (stack xs)

variable {x x' y y' : Forest}

theorem Same.pairs (h : Same x x') (g : Same y y') : Same (.pair x y) (.pair x' y') :=
  ⟨h.perm.append g.perm,fun v => and_congr (h.iff v) (g.iff v)⟩

theorem interchange (x y z u : Forest) :
    Same (.pair (.pair x y) (.pair z u)) (.pair (.pair x z) (.pair y u)) := by
  refine (assoc _ _ _).trans ((Same.pairs (Same.refl _) ?_).trans (assoc _ _ _).symm)
  exact (assoc _ _ _).symm.trans (((comm _ _).pairs (Same.refl _)).trans (assoc _ _ _))

theorem join_stack (xs ys : List Forest) : Same (stack (xs++ys)) (.pair (stack xs) (stack ys)) := by
  induction xs with
  | nil => exact (left_empty _).symm
  | cons x xs ih => exact ((Same.refl x).pairs ih).trans (assoc _ _ _).symm

theorem stack_perm {xs ys : List Forest} (h : xs.Perm ys) : Same (stack xs) (stack ys) := by
  induction h with
  | nil => exact .refl _
  | cons x _ ih => exact (Same.refl x).pairs ih
  | swap x y xs =>
    exact (assoc _ _ _).symm.trans (((comm _ _).pairs (.refl _)).trans (assoc _ _ _))
  | trans _ _ ih ig => exact ih.trans ig

theorem alone (x : Forest) : Same (stack [x]) x :=
  (comm x .empty).trans (left_empty _)

end Forest

namespace Crown
variable {b : Band} {j : ℕ}

def roots : {d : ℕ} → Crown b d → List ℕ
  | _, .leaf _ => []
  | _, .join x s t => x :: s.roots ++ t.roots

def groups : {d : ℕ} → Crown b d → List b.l.Group
  | _, .leaf u => [u]
  | _, .join _ s t => s.groups ++ t.groups

theorem separate (s : Crown b j) : Same s.initial
    (.pair (stack (s.roots.map single)) (stack (s.groups.map b.l.full))) := by
  induction s with
  | leaf u => exact (alone _).symm.trans (left_empty _).symm
  | @join j x s t ih it =>
    simp only [initial,Forest.insert,roots,groups,List.cons_append,List.map_cons,
      List.map_append,stack]
    refine ((Same.refl (single x)).pairs ((ih.pairs it).trans (interchange _ _ _ _))).trans ?_
    exact (assoc _ _ _).symm.trans (((Same.refl _).pairs (join_stack _ _).symm).pairs
      (join_stack _ _).symm)

theorem price_sum (s : Crown b j) (r : ℕ) :
    s.price r = (s.groups.map (b.shift r)).sum := by
  induction s <;> simp_all [price,groups]

end Crown

end
end HeapBounds.Upper
