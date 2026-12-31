import MSSC.PackLane

/-! Remove the suffix parameter of the fixed bank program. All data
on the two sides may be arbitrary signed sums and may contain repeats. -/
namespace MSSC.Edition2.Suffix
open Kron RAM.Flow.FuseK

abbrev Record (a m : Nat) := Word a m × Nat × Int × Int

variable {a b c m d A B : Nat} (Q : Nat) (T : Tensor3 a b c)
    (xs : List (Record a m)) (ys : List (Record b m))

def Layer (xs : List (Record a m)) (d A : Nat) :=
  ∀ x ∈ xs, x.2.1 < 2^d ∧ ones d x.2.1 = A

def pack (d k : Nat) (x : Record a m) : Raw a m 0 k :=
  (x.1, empty k, insert d x.2.1 x.2.2.1, x.2.2.2)

theorem layer_zero (k d : Nat) :
    ∀ x ∈ xs.map (pack d k), suffixWeight x.2.1 = 0 := by
  intro e he
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp he
  exact empty_weight _

instance (d x y z : Nat) : Decidable (Union d x y z) :=
  decidable_of_iff (∀ i : Fin d, cell x i + cell y i = cell z i)
    ⟨fun h j hj => h ⟨j,hj⟩,fun h i => h _ i.isLt⟩

def answer (d : Nat) (z : Word c m) (s : Nat) (w : Int) :=
  (xs.map fun x => (ys.map fun y =>
    if ExactFilter.hit Q (x.2.2.1+y.2.2.1-w) ∧ Union d x.2.1 y.2.1 s then
      x.2.2.2*y.2.2.2*Tensor.product m (fun i => T (x.1 i) (y.1 i) (z i))
    else 0).sum).sum

theorem answer_eq (hx : Layer xs d A) (hy : Layer ys d B)
    (k : Nat) (z : Word c m) (s : Nat) (hs : s < 2^d) (hw : ones d s = A+B) (w : Int) :
    rawSum (2^d*Q) T (xs.map (pack d k)) (ys.map (pack d k)) z (empty k) (insert d s w) =
      answer Q T xs ys d z s w := by
  simp only [rawSum,answer,List.map_map,Function.comp_def,pack,empty_disjoint,and_true]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x ix
  apply congrArg List.sum
  apply List.map_congr_left
  intro y iy
  have h := insert_hit x.2.2.1 y.2.2.1 w Q (hx _ ix).1 (hy _ iy).1 hs
    (by rw [(hx _ ix).2,(hy _ iy).2,hw])
  simp only [h]

end MSSC.Edition2.Suffix
