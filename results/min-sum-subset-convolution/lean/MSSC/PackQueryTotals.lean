import MSSC.PackTrueCell
import MSSC.FloorFilterMasks

/-! Reindex finite sums by a product of counters. Charge a tagged
congruence at full precision once for the matching offset. -/
namespace MSSC.Edition2.Dense
open Pack Kron FloorFilter.Packed FloorFilter.Tags

def total (n : Nat) (f : Fin n → Int) := accum (List.finRange n) f

theorem total_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    total n f = total n g := accum_congr fun i _ => h i

theorem total_pair (n m : Nat) (f : Fin (n*m) → Int) :
    total (n*m) f = total n fun i => total m fun j => f (pairFin i j) := by
  have eq := regroup (all_fin (n*m)) ((all_fin n).cross (all_fin m)) f
    (fun u => f (pairFin u.1 u.2)) (fun _ => True) (fun u => pairFin u.1 u.2)
    (fun _ _ => rfl) (fun _ h => False.elim (h trivial))
    (fun v _ => ⟨(leftFin v,rightFin v),trivial,pairFin_eta v⟩)
    (fun _ _ _ _ h => Prod.ext (pairFin_inj.mp h).1 (pairFin_inj.mp h).2)
  exact eq.trans (accum_product _ _ (fun i j => f (pairFin i j)))

theorem total_flip {n m : Nat} (f : Fin n → Fin m → Int) :
    (total n fun i => total m (f i)) = total m fun j => total n fun i => f i j :=
  accum_swap _ _ _

theorem total_range (n : Nat) (f : Nat → Int) :
    (total n fun i => f i.val) = accum (List.range n) f := by
  have eq : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro i h k
    simp
  rw [← eq]
  simp [total,accum,Function.comp_def]

theorem weighted_count {A : Type} (xs : List A) (f : A → Bool) (v : Int) :
    accum xs (fun a => if f a then v else 0) = (↑(xs.countP f):Int)*v := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [accum_cons,ih,List.countP_cons]
    split <;> simp [Int.add_mul,Int.add_comm]

theorem offsetSum (cs : List Lane) (x v : Int) :
    (total (4^cs.length) fun j =>
      if ExactFilter.hit (volume cs) (x-↑(offset cs j.val)) then v else 0) =
    if residue (volume cs) x ∈ offsets cs then v else 0 := by
  let test := fun u : Nat => x % volume cs == (u:Int) % volume cs
  have eq (u : Nat) : ExactFilter.hit (volume cs) (x-↑u) = test u := by
    apply Bool.eq_iff_iff.mpr
    rw [show x-↑u = x+0-↑u by omega,ExactFilter.hit_iff,Int.add_zero]
    exact beq_iff_eq.symm
  simp only [eq]
  rw [total_range _ (fun i => if test (offset cs i) then v else 0)]
  have t := weighted_count (offsets cs) test v
  rw [show (offsets cs).countP test = _ from match_count cs x] at t
  simp only [offsets,accum,List.map_map,Function.comp_def] at t ⊢
  rw [t]
  by_cases h : residue (volume cs) x ∈ List.map (offset cs) (List.range (4 ^ cs.length)) <;>
    simp [h]

end MSSC.Edition2.Dense
