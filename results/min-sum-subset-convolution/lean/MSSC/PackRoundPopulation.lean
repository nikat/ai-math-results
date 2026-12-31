import MSSC.PackRoundEvents

/-! Compare the number of open cells with the false mass by summing
one indicator per open cell. These lemmas include empty tasks. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter.Packed MSSC.Pack
variable {C K : Nat}

def pop (live : Fin C → Bool) := ((List.finRange C).filter live).length

theorem pop_le (live : Fin C → Bool) : pop live ≤ C := by
  simpa [pop] using List.length_filter_le live (List.finRange C)

theorem pop_zero {live : Fin C → Bool} (h : pop live = 0) (i : Fin C) : live i = false := by
  have z := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp h) i (List.mem_finRange _)
  exact Bool.eq_false_iff.mpr z

theorem over_one (live : Fin C → Bool) : over live (fun _ => 1) = ↑(pop live) := by
  have count (xs : List (Fin C)) :
      accum xs (fun i => if live i then (1:Int) else 0) = ↑(xs.filter live).length := by
    induction xs with
    | nil => rfl
    | cons i xs ih =>
      rw [accum_cons,ih,List.filter_cons]
      split <;> simp <;> omega
  exact count _

theorem accum_le {A : Type} {xs : List A} {f v : A → Int} (a : ∀ i ∈ xs, f i ≤ v i) :
    accum xs f ≤ accum xs v := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    rw [accum_cons,accum_cons]
    exact Int.add_le_add (a i List.mem_cons_self) (ih fun j hj => a j (List.mem_cons_of_mem _ hj))

theorem over_le {l m : Fin C → Bool} {f v : Fin C → Int}
    (a : ∀ i, (if l i then f i else 0) ≤ (if m i then v i else 0)) :
    over l f ≤ over m v := accum_le fun i _ => a i

theorem sum_const {A : Type} (xs : List A) (b : Int) :
    accum xs (fun _ => b) = (xs.length : Int)*b := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    rw [accum_cons,ih,List.length_cons,Int.natCast_add,Int.add_mul]
    simp [Int.add_comm]

theorem false_le (g : DataSet C K) (cs : List Lane) (live : Fin C → Bool) :
    Select.total (active g cs live) ≤ K * pop live := by
  have a (c : Fin C) : falseCount g cs c ≤ (K:Int) := by
    have b : falseCount g cs c ≤ accum (List.finRange K) (fun _ => 1) := by
      apply accum_le
      intro i _
      split <;> omega
    simpa only [sum_const,List.length_finRange,Int.mul_one] using b
  have cap : over live (falseCount g cs) ≤ (K:Int) * over live (fun _ => 1) := by
    unfold over
    rw [←mul_accum]
    apply accum_le
    intro c _
    by_cases p : live c = true
    · simpa [p] using a c
    · simp [p]
  rw [over_one,←Int.natCast_mul,←total_eq] at cap
  omega

end MSSC.Edition2.Rounds
