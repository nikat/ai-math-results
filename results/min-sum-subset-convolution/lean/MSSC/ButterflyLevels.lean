import MSSC.FlowStep
import MSSC.KronCubeBound

/-!
State after d butterfly stages. Every subtree of dimension d has
been transformed independently. At or above the dimension of the
whole cube the result stays equal to the complete transform.
-/
namespace MSSC.RAM.Flow.Butterfly
open Suffix

variable {n : Nat}

def level (b : Bin) (d : Nat) : {n : Nat} → Cube n → Cube n
  | 0, .leaf x => .leaf x
  | n+1, .fork l h =>
    if n < d then Cube.transform b.apply (.fork l h)
    else .fork (level b d l) (level b d h)

def Small (w : Nat) (x : Cube n) : Prop := ∀ i, (x.atMask i).natAbs ≤ 2^w

def Linear (b : Bin) : Prop :=
  ∀ a c, (b.apply a c).natAbs ≤ a.natAbs + c.natAbs

theorem Small.fork {w : Nat} {l h : Cube n} :
    Small w (.fork l h) ↔ Small w l ∧ Small w h := by
  constructor
  · intro small
    exact ⟨fun i => small (.cons false i),fun i => small (.cons true i)⟩
  · rintro ⟨lo,hi⟩ i
    cases i with
    | cons b i =>
      cases b
      · exact lo i
      · exact hi i

theorem level_fork (b : Bin) {d : Nat} (hd : d ≤ n) (l h : Cube n) :
    level b d (.fork l h) = .fork (level b d l) (level b d h) := by
  rw [level,ite_eq_right (Nat.not_lt_of_ge hd)]

theorem level_zero (b : Bin) (x : Cube n) : level b 0 x = x := by
  induction x with
  | leaf => rfl
  | fork l h il ih => rw [level_fork b (Nat.zero_le _),il,ih]

theorem level_saturated (b : Bin) {d : Nat} (hd : n ≤ d) (x : Cube n) :
    level b d x = Cube.transform b.apply x := by
  cases x with
  | leaf => rfl
  | @fork n l h => rw [level,ite_eq_left (show n < d from hd)]

theorem level_full (b : Bin) (x : Cube n) : level b n x = Cube.transform b.apply x :=
  level_saturated b (Nat.le_refl _) x

theorem level_bound {b : Bin} (lin : Linear b) {x : Cube n} {w : Nat}
    (small : Small w x) (d : Nat) : Small (d+w) (level b d x) := by
  induction x with
  | leaf x =>
    intro i
    exact Nat.le_trans (small i) (Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _))
  | @fork n l h il ih =>
    by_cases hd : d ≤ n
    · obtain ⟨lo,hi⟩ := Small.fork.mp small
      rw [level_fork b hd]
      exact Small.fork.mpr ⟨il lo,ih hi⟩
    · have sat : n+1 ≤ d := Nat.lt_of_not_ge hd
      rw [level_saturated b sat]
      intro i
      exact Nat.le_trans (Kron.transform_bound _ lin _ small i)
        (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right sat _))

end MSSC.RAM.Flow.Butterfly
