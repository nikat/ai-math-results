import HeapBounds.ReduceLinks

/-!
# Propagation of checked endpoint prices

Both adaptive experiments use the same transition rules after drawing
the initial state. Only that initial distribution is changed, so the
same substring argument applies to all three price columns.
-/
namespace HeapBounds.Truncation.Concrete.Count.Reduce
open TermCheck.Payload Routing Boundary Execute
noncomputable section
set_option maxRecDepth 15000
set_option maxHeartbeats 1200000
set_option Elab.async false

theorem agree_of_price {x : ℝ} (v : Value x) (q : Slice) (hp : 0 < q.den) (h : x = q.real) :
    agree v.part q = true := by
  have e := v.valid.trans h
  rw [Part.val,Slice.real,div_eq_div_iff (by exact_mod_cast v.part.pos.ne')
    (by exact_mod_cast hp.ne')] at e
  exact decide_eq_true (show 0 < q.den ∧
    (v.part.num:ℤ)*q.den = q.num*v.part.den from ⟨hp,by exact_mod_cast e⟩)

theorem triple (d : Dist layer5.S) (a b : Word) :
    plainCost d (Concrete.letters (a ++ true::true::true::b)) =
      plainCost d (Concrete.letters (a ++ true::b)) +
        2*(plainCost d (Concrete.letters (a ++ true::true::b)) -
          plainCost d (Concrete.letters (a ++ true::b))) := by
  have e := High.Steady.substring d (Concrete.letters a) (Concrete.letters b) 2
  rw [Nat.cast_ofNat] at e
  simp only [Concrete.letters,List.map_append,List.map_cons,ite_true]
  exact e

def column {d : Dist layer5.S} (v : Exact d) (col : Call → Slice) (e : Call) :=
  agree (Costed.price v (Concrete.letters e.word)).part (col e) = true

theorem column_step {d : Dist layer5.S} (v : Exact d) (col : Call → Slice)
    (x y e : Call) (a b : Word)
    (px : x.word = a ++ true::b) (py : y.word = a ++ true::true::b)
    (pe : e.word = a ++ true::true::true::b)
    (hc : aligned (col x) (col y) (col e) = true)
    (hx : column v col x) (hy : column v col y) : column v col e := by
  have eqx := match_value (Costed.price v (Concrete.letters x.word)) (col x) hx
  have eqy := match_value (Costed.price v (Concrete.letters y.word)) (col y) hy
  have hp := of_decide_eq_true hc
  apply agree_of_price (Costed.price v (Concrete.letters e.word)) _ hp.2.2.1
  rw [px] at eqx
  rw [py] at eqy
  rw [pe,triple,eqx,eqy,aligned_price hc]

theorem plain_step : Derives (fun e => plain e = true) := by
  intro x y e a b px py pe h _
  exact column_step fundamental Call.first x y e a b px py pe h

theorem change_iff (e : Call) (ne : e.word ≠ []) :
    Execute.change e = true ↔ column (initial true) Call.first e ∧
      column (initial false) Call.control e := by
  rw [Execute.change,ite_eq_right ne,Bool.and_eq_true]
  rfl

theorem adaptive_step : Derives (fun e => Execute.change e = true) := by
  intro x y e a b px py pe hf hc hx hy
  rw [change_iff x (by simp [px])] at hx
  rw [change_iff y (by simp [py])] at hy
  rw [change_iff e (by simp [pe])]
  exact ⟨column_step _ _ x y e a b px py pe hf hx.1 hy.1,
    column_step _ _ x y e a b px py pe hc hx.2 hy.2⟩

end
end HeapBounds.Truncation.Concrete.Count.Reduce
