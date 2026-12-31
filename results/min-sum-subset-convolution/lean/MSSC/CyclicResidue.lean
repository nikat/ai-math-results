import MSSC.CyclicCost
import MSSC.ExactDivides

/-! Signed residues for the exact modular selector. A single cyclic
product of two weighted histograms gives every residue query, including
those with negative inputs or repeated values. -/
namespace MSSC.Cyclic
open Kron
variable {Q : Nat}

/-- The representative of a signed value in the cyclic array. -/
def key (pos : 0 < Q) (x : Int) : Fin Q :=
  ⟨(x % (Q:Int)).toNat, by
    have := Int.emod_lt_of_pos x (Int.natCast_pos.mpr pos)
    omega⟩

theorem key_cast (pos : 0 < Q) (x : Int) : ((key pos x).val : Int) = x % (Q:Int) :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt (Int.natCast_pos.mpr pos)))

theorem key_sum (pos : 0 < Q) (x y : Int) :
    ((key pos x).val + (key pos y).val) % Q = (key pos (x+y)).val := by
  apply Int.natCast_inj.mp
  rw [Int.natCast_emod,Int.natCast_add,key_cast,key_cast,key_cast,←Int.add_emod]

theorem key_hit (pos : 0 < Q) (x y z : Int) :
    ((key pos x).val + (key pos y).val) % Q = (key pos z).val ↔
      ExactFilter.hit Q (x+y-z) = true := by
  rw [key_sum,←Int.natCast_inj,key_cast,key_cast,ExactFilter.hit_iff]

/-- The first component is the tested value. The second is its weight. -/
def histogram (pos : 0 < Q) (xs : List (Int × Int)) (i : Fin Q) : Int :=
  (xs.map (fun x => if i = key pos x.1 then x.2 else 0)).sum

theorem sigma_histogram (pos : 0 < Q) (xs : List (Int × Int)) (F : Fin Q → Int) :
    sigma Q (fun i => histogram pos xs i * F i) =
      (xs.map (fun x => x.2 * F (key pos x.1))).sum := by
  induction xs with
  | nil =>
    simp only [histogram,List.map_nil,List.sum_nil,Int.zero_mul]
    exact sigma_eq_zero _ fun _ => rfl
  | cons x xs ih =>
    have row (i : Fin Q) : histogram pos (x::xs) i * F i =
        (if i = key pos x.1 then x.2 * F i else 0) + histogram pos xs i * F i := by
      simp only [histogram,List.map_cons,List.sum_cons,Int.add_mul]
      split <;> simp
    rw [funext row,sigma_add,sigma_delta,ih,List.map_cons,List.sum_cons]

def matched (Q : Nat) (xs ys : List (Int × Int)) (z : Int) : Int :=
  (xs.map fun x => (ys.map fun y =>
    if ExactFilter.hit Q (x.1+y.1-z) then x.2*y.2 else 0).sum).sum

theorem histogram_match (pos : 0 < Q) (xs ys : List (Int × Int)) (z : Int) :
    convolution (histogram pos xs) (histogram pos ys) (key pos z) =
      matched Q xs ys z := by
  let test (i j : Fin Q) : Int :=
    if (i.val+j.val)%Q = (key pos z).val then 1 else 0
  have row (i : Fin Q) :
      (sigma Q fun j => if (i.val+j.val)%Q = (key pos z).val then
        histogram pos xs i * histogram pos ys j else 0) =
      histogram pos xs i * sigma Q (fun j => histogram pos ys j * test i j) := by
    rw [←sigma_left]
    apply congrArg (sigma Q)
    funext j
    unfold test
    split <;> simp
  rw [convolution,funext row,sigma_histogram,matched]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x _
  rw [←sigma_left]
  have swap (j : Fin Q) :
      x.2 * (histogram pos ys j * test (key pos x.1) j) =
      histogram pos ys j * (x.2 * test (key pos x.1) j) := by ac_rfl
  rw [funext swap,sigma_histogram]
  apply congrArg List.sum
  apply List.map_congr_left
  intro y _
  dsimp only [test]
  simp only [key_hit]
  split <;> simp [Int.mul_comm]

theorem solve_match {a : Nat} (ha : 0 < a) (pos : 0 < Q)
    (xs ys : List (Int × Int)) (z : Int) :
    (solve a pos (histogram pos xs) (histogram pos ys)).1[(key pos z).val] =
      matched Q xs ys z :=
  (solve_correct ha pos _ _ _).trans (histogram_match ..)

private def inject (pos : 0 < Q) (v : Vector Int Q) (x : Int × Int) : Vector Int Q :=
  let i := key pos x.1
  v.set i.val (v[i.val] + x.2)

/-- One indexed addition per occurrence, starting with Q zero cells. -/
def packed (pos : 0 < Q) (xs : List (Int × Int)) : Vector Int Q :=
  xs.foldl (inject pos) (Vector.replicate Q 0)

private theorem inject_get (pos : 0 < Q) (v : Vector Int Q) (x : Int × Int) (i : Fin Q) :
    (inject pos v x)[i.val] = v[i.val] + (if i = key pos x.1 then x.2 else 0) := by
  unfold inject
  rw [Vector.getElem_set]
  by_cases eq : i = key pos x.1
  · subst i; simp
  · have ne : (key pos x.1).val ≠ i.val := fun e => eq (Fin.ext e.symm)
    simp [eq,ne]

private theorem packed_from (pos : 0 < Q) (xs : List (Int × Int)) (v : Vector Int Q)
    (i : Fin Q) : (xs.foldl (inject pos) v)[i.val] = v[i.val] + histogram pos xs i := by
  induction xs generalizing v with
  | nil => simp [histogram]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,inject_get]
    simp only [histogram,List.map_cons,List.sum_cons,Int.add_assoc]

theorem packed_get (pos : 0 < Q) (xs : List (Int × Int)) (i : Fin Q) :
    (packed pos xs)[i.val] = histogram pos xs i := by
  rw [packed,packed_from,Vector.getElem_replicate,Int.zero_add]

/-- One call materializes all weighted queries. The reported scalar
count includes the two histogram scatters. -/
def queries (a : Nat) (pos : 0 < Q) (xs ys : List (Int × Int)) : Vector Int Q × Nat :=
  let f := packed pos xs
  let g := packed pos ys
  let result := solve a pos (fun i => f[i.val]) (fun i => g[i.val])
  (result.1,result.2 + xs.length + ys.length)

theorem queries_correct {a : Nat} (ha : 0 < a) (pos : 0 < Q)
    (xs ys : List (Int × Int)) (z : Int) :
    (queries a pos xs ys).1[(key pos z).val] = matched Q xs ys z := by
  simp only [queries,packed_get]
  exact solve_match ha pos xs ys z

theorem queries_cost {a : Nat} (ha : 0 < a) (pos : 0 < Q) (xs ys : List (Int × Int)) :
    (queries a pos xs ys).2 ≤
      multiplier (2^a) (depth a Q) * (Q*2^a*2^depth a Q) + xs.length + ys.length :=
  Nat.add_le_add_right (Nat.add_le_add_right (solve_cost ha pos _ _) _) _

end MSSC.Cyclic
