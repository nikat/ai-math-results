import MSSC.PackPlane

/-! A read of either refinement flag can depend on the original
input and the completed tables above the scaled arrays. Earlier
flags may already have been written during this traversal. -/
namespace MSSC.Edition2.Tape
open RAM RAM.Flow

variable {g : Nat}

noncomputable def flag (x : Tape g) (z : Index x.n) (b : Nat) : Int := by
  classical
  exact if Refine.Tag x.β x.k x.left x.right z (x.m (recordAddr x.n z.val)) ↑b then 1 else 0

def FlagReader (H : Tape g → Nat) (d : Tape g → Mem) : Prop :=
  ∀ (b : Nat), b < 2 → ∀ {I : Type} {D : Scope I} {q : I → Tape g},
    Live D q → (∀ i, D.h i = H (q i)) →
    (∀ i j, (q i).base 0 ≤ j → D.data i j = d (q i) j) →
    ∀ z : ∀ i, Index (q i).n, Reads D (fun i => (z i).val) →
      Read D (fun i => (q i).flag (z i) b)

theorem flag_pos (x : Tape g) (z : Index x.n) (b : Nat) :
    0 < x.flag z b ↔ Refine.Tag x.β x.k x.left x.right z (x.m (recordAddr x.n z.val)) ↑b := by
  unfold flag
  split <;> simp_all

theorem flag_small (x : Tape g) (z : Index x.n) (b : Nat) :
    0 ≤ x.flag z b ∧ Data 2 (x.flag z b) := by
  unfold flag
  split <;> unfold Data <;> decide

end MSSC.Edition2.Tape
