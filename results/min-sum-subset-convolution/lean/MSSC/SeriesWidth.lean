import MSSC.FlowProgram

/-! A bounded execution writes only words that fit. Untouched memory
can be arbitrary, including values wider than the current bound. -/
namespace MSSC.RAM.Flow

variable {H W l : Nat} {c : Cmd} {st t : Mem}

theorem Single.data_or_same {o : Op} (ev : Single H W o st t) (j : Nat) :
    Data W (t j) ∨ t j = st j := by
  cases ev <;> unfold write <;> split
  all_goals first | exact Or.inl (by assumption) | exact Or.inr rfl

private theorem data_trans {x y z : Int} (h : Data W y ∨ y = x) (k : Data W z ∨ z = y) :
    Data W z ∨ z = x := by
  rcases k with k | rfl
  · exact .inl k
  · exact h

theorem Eval.data_or_same (ev : Eval H W c st t l) (j : Nat) :
    Data W (t j) ∨ t j = st j := by
  induction ev with
  | skip | done => exact .inr rfl
  | op action => exact action.data_or_same j
  | seq _ _ h k | again _ _ _ _ _ _ h k => exact data_trans h k
  | thenPos _ _ _ _ _ h | elseNonpos _ _ _ h => exact h

theorem Eval.keep_data (ev : Eval H W c st t l) (j : Nat) (init : Data W (st j)) :
    Data W (t j) := by
  exact (ev.data_or_same j).elim id (fun same => same.symm ▸ init)

end MSSC.RAM.Flow
