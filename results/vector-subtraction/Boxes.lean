import Bridge

namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 1200000


def lim (L : Int) := 6*L+1
def Off (L X : Int) := 0 ≤ X ∧ X < 2*L-1
def Box (L i : Int) := -10 ≤ i ∧ i < lim L
def condA (L X Y i j : Int) :=
  j+2 ≤ i ∨ (i = j+1 ∧ X+5 ≤ Y+2*L) ∨ (i = j ∧ X+2 ≤ Y)
def condB (L i j : Int) :=
  0 ≤ j ∧ j ≤ i ∧ i < j+2*L ∧ (j ≥ 1 ∨ i ≤ j+1) ∧ (j ≥ 2 ∨ i < j+L)

-- Only the first five rows of the oriented diagonal condition are tested.
def edgeA (i j : Int) := j ≤ 0 ∨ i ≤ j+2
def failsB (L i j : Int) :=
  (j = 0 ∧ 2 ≤ i ∧ i < L) ∨ (j = 1 ∧ L+1 ≤ i ∧ i ≤ 2*L)

def Window (L : Int) : Prop :=
  ∀ X Y i j, Off L X → Off L Y → Box L i → Box L j →
  (i ≤ 4*L → edgeA i j → condA L X Y i j → atIndex L X Y i j ≠ 4 →
    atIndex L X Y i j = atIndex L X Y (i+2*L) (j+2)) ∧
  (j ≤ 4 → condB L i j →
    atIndex L X Y i j = atIndex L X Y (i+(2*L+2)) (j+(2*L+2))) ∧
  (X = 2*L-2 → Y = 2 → failsB L i j →
    atIndex L X Y i j ≠ atIndex L X Y (i+(2*L+2)) (j+(2*L+2)))

variable {L X Y i j : Int}

theorem strict_edge (hL : L ≥ 3) (hX : Off L X) (hi : Box L i) (hj : Box L j)
    (e : 0 ≤ X+2*i+(2*L-1)*j) : -10 < j := by
  unfold Box lim at hi hj
  unfold Off at hX
  apply Classical.byContradiction
  intro h
  rw [show j = -10 by omega] at e
  omega


end Grundy
