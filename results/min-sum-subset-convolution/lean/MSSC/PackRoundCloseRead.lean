import MSSC.PackRoundCloseMinimum

/-! Pointwise RAM operations for the close flags and the table of
least recovered bit sums. A flag occupies a signed word 0 or 1. -/
namespace MSSC.Edition2.Rounds

variable {I : Type} {S : Scope I} {initial R : I → Nat} {z : I → Int}

theorem read_update (old : Reads S initial) (radix : Reads S R) (value : Read S z) :
    Reads S (fun i => min (initial i) (decode (R i) (z i))) :=
  old.min (read_decode radix value)

theorem read_runningMin {entry : I → Nat → Nat} {r : I → Nat}
    (old : Reads S fun i => runningMin (initial i) (entry i) (r i))
    (next : Reads S fun i => entry i (r i)) :
    Reads S fun i => runningMin (initial i) (entry i) (r i+1) :=
  old.min next

private theorem read_if_zero {yes no : I → Int} (value : Read S z)
    (a : Read S yes) (b : Read S no) :
    Read S (fun i => if z i = 0 then yes i else no i) := by
  apply (value.ifPos b (((Read.literal _ 0).sub value).ifPos b a)).congr
  intro i
  split <;> split <;> first | omega | (split <;> omega)

variable {C : I → Nat} {live : ∀ i, Fin (C i) → Bool}
    {N X Y Z : ∀ i, Fin (C i) → Int} {c : ∀ i, Fin (C i)}

theorem read_closed
    (on : Read S fun i => if live i (c i) then 1 else 0)
    (number : Read S fun i => N i (c i)) (first : Read S fun i => X i (c i))
    (second : Read S fun i => Y i (c i)) (target : Read S fun i => Z i (c i)) :
    Read S fun i => if closed (live i) (N i) (X i) (Y i) (Z i) (c i) then 1 else 0 := by
  apply (read_if_zero ((first.add second).sub (target.mul number)) on (.literal _ 0)).congr
  intro i
  by_cases h : X i (c i) + Y i (c i) - Z i (c i) * N i (c i) = 0 <;> simp [closed,h]

theorem read_nextLive
    (on : Read S fun i => if live i (c i) then 1 else 0)
    (number : Read S fun i => N i (c i)) (first : Read S fun i => X i (c i))
    (second : Read S fun i => Y i (c i)) (target : Read S fun i => Z i (c i)) :
    Read S fun i => if nextLive (live i) (N i) (X i) (Y i) (Z i) (c i) then 1 else 0 := by
  apply (read_if_zero ((first.add second).sub (target.mul number)) (.literal _ 0) on).congr
  intro i
  by_cases h : X i (c i) + Y i (c i) - Z i (c i) * N i (c i) = 0 <;> simp [nextLive,h]

end MSSC.Edition2.Rounds
