import MSSC.PackQueryTotals

/-! Expand a count at any precision, including precision one.
Repeated residues are retained until the full modulus is reached. -/
namespace MSSC.Edition2.Dense
open Pack FloorFilter FloorFilter.Packed

theorem offsets_count (cs : List Lane) (x : Int) (q : Nat) :
    ((offsets cs).countP (fun u : Nat => x % q == (u:Int) % q):Int) =
      total (4^cs.length) fun i =>
        if ExactFilter.hit q (x - ↑(offset cs i.val)) then 1 else 0 := by
  let test := fun u : Nat => x % q == (u:Int) % q
  have eq (u : Nat) : ExactFilter.hit q (x-↑u) = test u := by
    apply Bool.eq_iff_iff.mpr
    rw [show x-↑u = x+0-↑u by omega,ExactFilter.hit_iff,Int.add_zero]
    exact beq_iff_eq.symm
  simp only [eq]
  rw [total_range _ (fun i => if test (offset cs i) then 1 else 0)]
  have t := weighted_count (offsets cs) test 1
  rw [Int.mul_one] at t
  simp only [offsets,accum,List.map_map,Function.comp_def] at t ⊢
  exact t.symm

theorem score_sum (xs : List Tags.Event) (cs : List Lane) (b : Nat) (g : Tags.Table)
    (q w : Nat) :
    (Tags.score (Tags.cohort xs b) (offsets cs) g q w:Int) =
      accum xs fun e => if e.last = b then
        total (4^cs.length) fun i =>
          if ExactFilter.hit q (e.eval g w - ↑(offset cs i.val)) then 1 else 0
        else 0 := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold Tags.score Tags.cohort at *
    rw [List.filter_cons,accum_cons]
    by_cases h : e.last = b
    · rw [ite_eq_left (beq_iff_eq.mpr h),List.map_cons,List.sum_cons,Int.natCast_add,
        ih,ite_eq_left h]
      exact congrArg (· + _) (offsets_count cs (e.eval g w) q)
    · rw [ite_eq_right (mt beq_iff_eq.mp h),ih,ite_eq_right h,Int.zero_add]

theorem hit_sum (xs : List Tags.Event) (cs : List Lane) (g : Tags.Table) :
    (xs.countP (Tags.hit cs g):Int) =
      accum xs fun e => total (4^cs.length) fun i =>
        if ExactFilter.hit (volume cs) (e.result g - ↑(offset cs i.val)) then 1 else 0 := by
  rw [← Tags.pay_eq]
  unfold Tags.pay
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    rw [List.map_cons,List.sum_cons,Int.natCast_add,ih,accum_cons,
      offsets_count cs (e.result g) (volume cs)]

end MSSC.Edition2.Dense
