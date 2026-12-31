import MSSC.PackTally
import MSSC.PackQueryTotals
import MSSC.PackRoundCounts

/-! Sum signed entries of a table in one pass. Extend a finite
index by zero only to apply the natural-number loop combinator. -/
namespace MSSC.Edition2.Dense
open Pack

private theorem tally_range (n : Nat) (f : Nat → Int) :
    tally f n = accum (List.range n) f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally,ih,List.range_succ,accum_append,accum_cons,accum_nil,Int.add_zero]

variable {I : Type} {S : Scope I} {C r : I → Nat}
    {entry : ∀ i, Fin (C i) → Int} {live : ∀ i, Fin (C i) → Bool}
    {κ : ∀ i, Fin (C i) → Nat}

theorem read_total (cnt : Reads S C)
    (read : Read (S.pick C) (fun a => entry a.1 a.2)) :
    Scan S (fun i => total (C i) (entry i)) C := by
  let f := fun i j => if h : j < C i then entry i ⟨j,h⟩ else 0
  have val : Read (S.pick C) (fun a => f a.1 a.2.val) :=
    read.congr fun a => by simp only [f,dite_eq_left a.2.isLt]
  apply (Read.tally (f:=f) cnt val).congr
  intro i
  rw [tally_range,← total_range]
  exact total_congr fun j => dite_eq_left j.isLt

theorem read_normalize (cnt : Reads S C) (scale : Reads S (fun i => 2^r i))
    (on : Read (S.pick C) (fun a => if live a.1 a.2 then 1 else 0))
    (read : Read (S.pick C) (fun a => entry a.1 a.2))
    (mult : Reads (S.pick C) (fun a => κ a.1 a.2)) :
    Scan S (fun i => Rounds.normalize (entry i) (live i) (κ i) (r i)) C := by
  have ratio := (scale.view (View.pick S C)).div mult
  apply read_total (entry:=fun i c =>
    if live i c then (↑(2^r i / κ i c : Nat):Int) * entry i c else 0) cnt
  apply (on.mul (Read.mul ratio read)).congr
  intro a
  split <;> simp

end MSSC.Edition2.Dense
