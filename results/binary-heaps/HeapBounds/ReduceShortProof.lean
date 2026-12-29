import HeapBounds.ReduceShortData

/-!
# Propagation across the first high run followed by a low

The two erasure laws are arguments, so that the finite arithmetic
check and its application are independent of their transition proof.
The second is also derived from the first by the high-only recurrence.
-/
namespace HeapBounds.Truncation.Concrete.Count.Reduce.Short
open TermCheck.Payload Routing Boundary Execute
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000
set_option Elab.async false

def One := ∀ (d : Dist layer5.S) (a b : Guard.Word),
  plainCost d (a ++ .H :: .L :: b) =
    plainCost d (a ++ .L :: b) + (plainCost d (a ++ [.H,.H])-plainCost d (a ++ [.H]))

def Two := ∀ (d : Dist layer5.S) (a b : Guard.Word),
  plainCost d (a ++ .H :: .H :: .L :: b) =
    plainCost d (a ++ .L :: b) + 2*(plainCost d (a ++ [.H,.H])-plainCost d (a ++ [.H]))

theorem twice (h : One) : Two := by
  intro d a b
  have e := h d (a ++ [.H]) b
  simp only [List.append_assoc,List.cons_append,List.nil_append] at e
  have p := High.Steady.substring d a [] 2
  rw [List.append_nil,Nat.cast_ofNat] at p
  change plainCost d (a ++ [.H,.H,.H]) =
    plainCost d (a ++ [.H]) + 2*(plainCost d (a ++ [.H,.H])-plainCost d (a ++ [.H])) at p
  rw [e,h d a b,p]
  ring

theorem encoded (h : One) (g : Two) (d : Dist layer5.S)
    (a b : Word) (k : ℕ) (hk : k = 1 ∨ k = 2) :
    plainCost d (Concrete.letters (run a b k)) =
      plainCost d (Concrete.letters (a ++ false::b)) +
        k*(plainCost d (Concrete.letters (a ++ [true,true])) -
          plainCost d (Concrete.letters (a ++ [true]))) := by
  rcases hk with rfl|rfl
  · rw [Nat.cast_one,one_mul]
    simp only [run,Concrete.letters,List.map_append]
    exact h d (Concrete.letters a) (Concrete.letters b)
  · rw [Nat.cast_ofNat]
    simp only [run,Concrete.letters,List.map_append]
    exact g d (Concrete.letters a) (Concrete.letters b)

theorem column_short (h : One) (g : Two) {d : Dist layer5.S} (v : Exact d) (col : Call → Slice)
    (x y u e : Call) (a b : Word) (k : ℕ) (hk : k = 1 ∨ k = 2)
    (px : x.word = a ++ [true]) (py : y.word = a ++ [true,true])
    (pu : u.word = a ++ false::b) (pe : e.word = run a b k)
    (hc : linear k (col x) (col y) (col u) (col e) = true)
    (hx : column v col x) (hy : column v col y) (hu : column v col u) : column v col e := by
  have eqx := match_value (Costed.price v (Concrete.letters x.word)) (col x) hx
  have eqy := match_value (Costed.price v (Concrete.letters y.word)) (col y) hy
  have equ := match_value (Costed.price v (Concrete.letters u.word)) (col u) hu
  have hp := of_decide_eq_true hc
  apply agree_of_price (Costed.price v (Concrete.letters e.word)) _ hp.2.2.2.1
  rw [px] at eqx
  rw [py] at eqy
  rw [pu] at equ
  rw [pe,encoded h g d a b k hk,eqx,eqy,equ,linear_price hc]

theorem plain_step (h : One) (g : Two) : Propagates (fun e => plain e = true) := by
  intro x y u e a b k hk px py pu pe hprice _
  exact column_short h g fundamental Call.first x y u e a b k hk px py pu pe hprice

theorem adaptive_step (h : One) (g : Two) : Propagates (fun e => Execute.change e = true) := by
  intro x y u e a b k hk px py pu pe hf hc hx hy hu
  rw [change_iff x (by simp [px])] at hx
  rw [change_iff y (by simp [py])] at hy
  rw [change_iff u (by simp [pu])] at hu
  rw [change_iff e (by simp [pe,run])]
  exact ⟨column_short h g _ _ x y u e a b k hk px py pu pe hf hx.1 hy.1 hu.1,
    column_short h g _ _ x y u e a b k hk px py pu pe hc hx.2 hy.2 hu.2⟩

theorem base_iff (h : One) (g : Two) : ordinaryCheck = true ↔ ordinary = true := by
  constructor
  · intro z
    exact List.all_eq_true.mpr fun e he => List.all_eq_true.mp z e (List.mem_filter.mp he).1
  · intro z
    apply Reduce.ordinary_iff.mpr
    exact List.all_eq_true.mpr (propagate false baseData5 ordinary_links (plain_step h g)
      (List.all_eq_true.mp ordinary_high) (base_terminal z))

theorem alt_iff (h : One) (g : Two) (hh : adaptiveHigh.all Execute.change = true) :
    adaptiveCheck = true ↔ adaptive = true := by
  constructor
  · intro z
    exact List.all_eq_true.mpr fun e he => List.all_eq_true.mp z e (List.mem_filter.mp he).1
  · intro z
    apply Reduce.adaptive_iff.mpr
    exact ⟨hh,List.all_eq_true.mpr (propagate true adaptiveData5 adaptive_links (adaptive_step h g)
      (List.all_eq_true.mp (adaptive_high hh)) (List.all_eq_true.mp z))⟩

theorem reduced (h : One) (g : Two) (hh : adaptiveHigh.all Execute.change = true) :
    Execute.tested = true ↔ remaining = true := by
  simp only [Execute.tested,remaining,Bool.and_eq_true,base_iff h g,alt_iff h g hh]

theorem endpoint_prices (h : One) (g : Two) (hh : adaptiveHigh.all Execute.change = true)
    (r : remaining = true) : EndpointPrices :=
  prices_of_checks ((reduced h g hh).mpr r)

end
end HeapBounds.Truncation.Concrete.Count.Reduce.Short

#print axioms HeapBounds.Truncation.Concrete.Count.Reduce.Short.twice
#print axioms HeapBounds.Truncation.Concrete.Count.Reduce.Short.endpoint_prices
