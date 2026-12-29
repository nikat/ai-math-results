import HeapBounds.Deal

/-!
# The path observed in a synthesized fifteen-key order

A seven's internal decisions are unchanged when its ranks are embedded
among the fifteen. On the winning side the three selected keys therefore
have their original seven-key ranks. Comparison with the free key reduces
to testing its insertion position against their positions before insertion.
-/

namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven (Block Triple)
open HeapBounds.Seven.Path (winner leaf)
noncomputable section

private theorem ambient_decide (q : Ranks 15) (e : Fin 7 ↪ Fin 15)
    (a b : ℕ) (ha : a < 7) (hb : b < 7) :
    decide (localAmbient q e a > localAmbient q e b) = decide (a > b) := by
  have h := compress_le e q ((compress e q).symm ⟨a,ha⟩)
    ((compress e q).symm ⟨b,hb⟩)
  simp only [Equiv.apply_symm_apply,Fin.le_def] at h
  apply decide_eq_decide.mpr
  simp only [localAmbient,dite_eq_left ha,dite_eq_left hb]
  simp only [gt_iff_lt,← not_le]
  exact not_congr h.symm

private theorem winner_local (q : Ranks 15) (e : Fin 7 ↪ Fin 15) (t : Block)
    (h : ∀ r ∈ t.keys, r < 7) :
    winner (liftBlock (localAmbient q e) t) = winner t := by
  unfold liftBlock liftTriple winner
  dsimp only
  rw [ambient_decide q e _ _ (h _ (by simp [Block.keys,Triple.keys]))
    (h _ (by simp [Block.keys,Triple.keys]))]

private theorem selected_local (q : Ranks 15) (e : Fin 7 ↪ Fin 15) (t : Block)
    (h : ∀ r ∈ t.keys, r < 7) :
    Seven.Path.selected (liftBlock (localAmbient q e) t) =
      liftTriple (localAmbient q e) (Seven.Path.selected t) := by
  unfold Seven.Path.selected
  rw [winner_local q e t h]
  split <;> rfl

private theorem leaf_local (q : Ranks 15) (e : Fin 7 ↪ Fin 15) (t : Block)
    (h : ∀ r ∈ t.keys, r < 7) :
    leaf (liftBlock (localAmbient q e) t) = localAmbient q e (leaf t) := by
  have hi : (Seven.Path.selected t).first < 7 := by
    apply h
    unfold Seven.Path.selected
    split <;> simp [Block.keys,Triple.keys]
  have hj : (Seven.Path.selected t).other < 7 := by
    apply h
    unfold Seven.Path.selected
    split <;> simp [Block.keys,Triple.keys]
  unfold leaf
  rw [selected_local q e t h]
  unfold liftTriple
  dsimp only
  rw [ambient_decide q e _ _ hi hj,apply_ite (localAmbient q e)]

private theorem seven_keys_lt (w : Ranks 7) : ∀ r ∈ (sevenBlock w).keys, r < 7 := by
  intro r hr
  have h := (Seven.inputs_sound _ (array_mem w)).2
  exact List.mem_range.mp (((Seven.inputs_exact _).mp (array_mem w)).mem_iff.mp
    (h.mem_iff.mp hr))

private theorem rank_test (x : Fin 15) (j : Fin 14) :
    x.val > (x.succAbove j).val ↔ x.val > j.val :=
  Fin.succAbove_lt_iff_castSucc_lt x j

private theorem inserted_climb (s : Slots) (j : Fin 6) (x : Fin 15) :
    (if x.val > (x.succAbove (pos s j).castSucc).val then
      if x.val > (x.succAbove (pos s 5).castSucc).val then
        if x.val > (x.succAbove 13).val then Rise.seven else Rise.three
      else Rise.leaf
    else Rise.none) = climbAt s j x := by
  have h : (pos s j).val ≤ (pos s 5).val :=
    (s.1.orderEmbOfFin s.2).monotone (show j ≤ (5 : Fin 6) by omega)
  simp only [rank_test, Fin.val_castSucc,show (13 : Fin 14).val = 13 from rfl,climbAt]
  split_ifs <;> first | rfl | omega

private theorem local_climb (q : Ranks 15) (e : Fin 7 ↪ Fin 15) (w : Ranks 7)
    (s : Slots) (x : Fin 15) (hw : compress e q = w)
    (hr : ∀ k : ℕ, k < 7 → localAmbient q e k =
      (x.succAbove (if h : k < 6 then (pos s ⟨k,h⟩).castSucc else 13)).val) :
    ascent x.val (localBlock q e).root (Seven.Path.selected (localBlock q e)) =
      climbAt s (leafIndex w) x := by
  let t := localBlock q e
  have he : t = liftBlock (localAmbient q e) (sevenBlock w) := by
    unfold t localBlock sevenBlock
    rw [hw]
  have h₀ : t.root = (x.succAbove 13).val := by
    rw [he]
    change localAmbient q e (sevenBlock w).root = _
    rw [(sevenShape w).1]
    exact hr 6 (by decide)
  have h₁ : (Seven.Path.selected t).root = (x.succAbove (pos s 5).castSucc).val := by
    rw [he,selected_local _ _ _ (seven_keys_lt w)]
    change localAmbient q e (Seven.Path.selected (sevenBlock w)).root = _
    rw [(sevenShape w).2.1]
    exact hr 5 (by decide)
  have h₂ : leaf t = (x.succAbove (pos s (leafIndex w)).castSucc).val := by
    rw [he,leaf_local _ _ _ (seven_keys_lt w), ← leafIndex_val,
      hr _ (by omega),dite_eq_left (leafIndex w).isLt]
  change (if x.val > leaf t then
          if x.val > (Seven.Path.selected t).root then
            if x.val > t.root then Rise.seven else Rise.three
          else Rise.leaf
        else Rise.none) = _
  rw [h₀,h₁,h₂]
  exact inserted_climb s _ x

private theorem local_root (q : Ranks 15) (e : Fin 7 ↪ Fin 15) (w : Ranks 7)
    (hw : compress e q = w) : (localBlock q e).root = localAmbient q e 6 := by
  rw [localBlock,hw]
  change localAmbient q e (sevenBlock w).root = _
  rw [(sevenShape w).1]

private theorem local_marks (q : Ranks 15) (e : Fin 7 ↪ Fin 15) (w : Ranks 7)
    (hw : compress e q = w) : marks (localBlock q e) = marks (sevenBlock w) := by
  rw [localBlock,hw,marks_lift]
  rfl

private theorem local_direction (q : Ranks 15) (e : Fin 7 ↪ Fin 15) (w : Ranks 7)
    (hw : compress e q = w) : winner (localBlock q e) = winner (sevenBlock w) := by
  rw [localBlock,hw]
  exact winner_local _ _ _ (seven_keys_lt w)

/-- The two compressed orders, the insertion rank and the positions of
the winning seven suffice. Only the root bound is needed on the losing
side. -/
theorem view_from_positions (l : Bool) (w u : Ranks 7) (s : Slots) (x : Fin 15)
    (q : Ranks 15) (hx : q 0 = x)
    (hw : compress (if l then left7 else right7) q = w)
    (hu : compress (if l then right7 else left7) q = u)
    (hr : ∀ k : ℕ, k < 7 → localAmbient q (if l then left7 else right7) k =
      (x.succAbove (if h : k < 6 then (pos s ⟨k,h⟩).castSucc else 13)).val)
    (hl : localAmbient q (if l then right7 else left7) 6 < (x.succAbove 13).val) :
    view q =
      (if l then marks (sevenBlock w) else marks (sevenBlock u),
       if l then marks (sevenBlock u) else marks (sevenBlock w),
       ⟨l, winner (sevenBlock w), climbAt s (leafIndex w) x⟩) := by
  have hroot : (localBlock q (if l then right7 else left7)).root <
      (localBlock q (if l then left7 else right7)).root := by
    rw [local_root _ _ _ hu,local_root _ _ _ hw,hr 6 (by decide)]
    exact hl
  have hm := local_marks q _ w hw
  have hn := local_marks q _ u hu
  have hd := local_direction q _ w hw
  have hc := local_climb q _ w s x hw hr
  unfold view
  rw [hx]
  change (marks (localBlock q left7),marks (localBlock q right7),
      (let side := decide ((localBlock q left7).root > (localBlock q right7).root)
       let t := if side then localBlock q left7 else localBlock q right7
       Path.mk side (winner t) (ascent x.val t.root (Seven.Path.selected t)))) = _
  cases l <;> simp only [ite_true,Bool.false_eq_true,ite_false] at hroot hm hn hd hc ⊢
  · rw [decide_eq_false (not_lt_of_gt hroot)]
    simp only [hm,hn,hd,hc,Bool.false_eq_true,ite_false]
  · rw [decide_eq_true hroot]
    simp only [hm,hn,hd,hc,ite_true]

/-- The complete observation under the shuffle equivalence. -/
theorem deal_view (l : Bool) (w u : Ranks 7) (s : Slots) (x : Fin 15) :
    view (deal (l,w,u,s,x)) =
      (if l then marks (sevenBlock w) else marks (sevenBlock u),
       if l then marks (sevenBlock u) else marks (sevenBlock w),
       ⟨l, winner (sevenBlock w), climbAt s (leafIndex w) x⟩) :=
  view_from_positions l w u s x _ (deal_free l w u s x) (deal_winner l w u s x)
    (deal_loser l w u s x) (deal_win_rank l w u s x) (deal_lose_rank l w u s x 6 (by decide))

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.deal_view
