import MSSC.PackTurn
import MSSC.PackPolynomial

/-! Relate pointwise lookups on any output role to the same weighted
trilinear sum. Entries can be repeated in each list. -/
namespace MSSC.Edition2.Suffix
open Kron

variable {a b c m : Nat} (Q : Nat) (T : Tensor3 a b c) (d : Nat)
    (xs : List (Record a m)) (ys : List (Record b m)) (zs : List (Record c m))

def probe :=
  (zs.map fun z => z.2.2.2*answer Q T xs ys d z.1 z.2.1 z.2.2.1).sum

private theorem mul_sum {A : Type} (u : Int) (l : List A) (f : A → Int) :
    u*(l.map f).sum = (l.map fun v => u*f v).sum := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Int.mul_add,ih]

theorem expand :
    probe Q T d xs ys zs =
    (zs.map fun z => (xs.map fun x => (ys.map fun y => entry Q T d x y z).sum).sum).sum := by
  simp only [probe,answer,mul_sum,entry]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z _
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  split <;> simp

theorem free_first :
    probe Q T d xs ys zs =
      probe Q (fun j k i => T i j k) d ys (zs.map (dual d)) (xs.map (dual d)) := by
  simp only [expand,List.map_map,Function.comp_def,turn]
  refine (Pack.accum_swap zs xs (fun z x => (ys.map fun y => entry Q T d x y z).sum)).trans ?_
  unfold Pack.accum
  apply congrArg List.sum
  exact List.map_congr_left fun x _ => Pack.accum_swap zs ys (fun z y => entry Q T d x y z)

theorem free_second :
    probe Q T d xs ys zs =
      probe Q (fun k i j => T i j k) d (zs.map (dual d)) xs (ys.map (dual d)) := by
  rw [free_first,free_first Q (fun j k i => T i j k)]
  simp only [List.map_map,Function.comp_def,dual_twice]
  rw [show xs.map (fun x => x) = xs by simp]

end MSSC.Edition2.Suffix
