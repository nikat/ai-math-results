import MSSC.PackPassExecute

/-! Transport a program on scheduled dispatches to the common cell
and cut indices. The row dimensions do not depend on the length of
the active prefix. -/
namespace MSSC.Edition2.Dense.Pass
open Block Contraction

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Pass p} {T R : I → Nat}

theorem Worker.of_round (g : I → Nat → Pattern p) (n K C : I → Nat)
    (len : ∀ i, (w i).v.n = n i) (cuts : ∀ i, (w i).v.cutCount = K i)
    (cnt : ∀ i, (w i).v.cellCount = C i) (same : ∀ i j, (w i).point j = g i j)
    (run : ∀ {J : Type} {D : Scope J} {q : J → I}, Extends S D q →
      ∀ {j : J → Nat}, Reads D j → (∀ i, j i ≤ Rounds.jMax (n (q i)) (K (q i))) →
      ∀ {t : J → Trial}, Trial.Input D (fun i => (g (q i) (j i)).n)
        (fun i => C (q i)) t →
      (∀ i, Rounds.Uniform (n (q i)) (j i) (t i).cs) →
      ∀ (o : Output) (l : Leg) {dest : J → Nat}, Reads D D.h → Reads D dest →
      (∀ i, 80 ≤ D.h i) → (∀ i k, k < 80 → D.data i k = 0) →
      (∀ i, D.h i + R (q i) ≤ dest i) →
      Increment D dest (fun i => Back.size o (g (q i) (j i)) l)
        (fun i => T (q i)) (fun i => (t i).corrected (g (q i) (j i)) o l)) :
    Worker S w T R := by
  intro J D q ctx j rd step t data unif o l dest base addr reg zero room
  have st (i : J) : j i ≤ Rounds.jMax (n (q i)) (K (q i)) := by
    rw [← len,← cuts]
    exact step i
  have uni (i : J) : Rounds.Uniform (n (q i)) (j i) (t i).cs :=
    len (q i) ▸ unif i
  have N : (fun i => (w (q i)).v.n) = (fun i => (g (q i) (j i)).n) := by
    funext i
    rw [← same]
    rfl
  have size : (fun i => (w (q i)).v.cellCount) = (fun i => C (q i)) := funext fun _ => cnt _
  rw [N,size] at data
  have act := run ctx rd st data uni o l base addr reg zero room
  have span : (fun i => Back.size o (g (q i) (j i)) l) =
      (fun i => Back.size o (w (q i)).v l) := by
    funext i
    rw [← same]
    cases o <;> cases l <;> rfl
  rw [span] at act
  apply act.congr
  intro i k
  rw [same]

end MSSC.Edition2.Dense.Pass
