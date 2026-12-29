import HeapBounds.Slots

/-!
# Factoring a fifteen-key order

Remove the free key. The winning seven occupies the maximum and six
chosen positions in the remaining thirteen. In each child its internal
rank order determines which key occupies each of its positions. Finally
insert the free key, preserving the order of all fourteen old keys.
-/
namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
noncomputable section

private def highOrder (s : Slots) (j : Fin 7) : Fin 14 :=
  if h : j.val < 6 then (pos s ⟨j.val,h⟩).castSucc else 13

private theorem other_card (s : Slots) : s.valᶜ.card = 7 := by
  rw [Finset.card_compl, Fintype.card_fin, s.property]

private def lowOrder (s : Slots) (j : Fin 7) : Fin 14 :=
  (s.valᶜ.orderEmbOfFin (other_card s) j).castSucc

private theorem high_increasing (s : Slots) : StrictMono (highOrder s) := by
  intro i j h
  have h₀ : i.val < 6 := by omega
  rw [highOrder,dite_eq_left h₀,highOrder]
  split
  · exact Fin.castSucc_lt_castSucc_iff.mpr ((s.val.orderEmbOfFin s.property).strictMono
      (show (⟨i.val,h₀⟩ : Fin 6) < ⟨j.val,by assumption⟩ from h))
  · exact Fin.castSucc_lt_last _

private theorem low_increasing (s : Slots) : StrictMono (lowOrder s) := by
  intro i j h
  exact Fin.castSucc_lt_castSucc_iff.mpr
    ((s.valᶜ.orderEmbOfFin (other_card s)).strictMono h)

private theorem separated (s : Slots) (i j : Fin 7) : highOrder s i ≠ lowOrder s j := by
  unfold highOrder lowOrder
  split
  · rename_i h
    intro eq
    have h₁ : pos s ⟨i.val,h⟩ ∈ s.val :=
      s.val.orderEmbOfFin_mem s.property _
    rw [Fin.castSucc_inj.mp eq] at h₁
    exact Finset.mem_compl.mp (s.valᶜ.orderEmbOfFin_mem (other_card s) j) h₁
  · exact (Fin.castSucc_lt_last _).ne'

private theorem high_injective : Function.Injective highOrder := by
  intro s t eq
  have f : pos s = pos t := by
    funext j
    have he := congrFun eq j.castSucc
    have h₁ : j.castSucc.val < 6 := j.isLt
    rw [highOrder,highOrder,dite_eq_left h₁,dite_eq_left h₁] at he
    exact Fin.castSucc_inj.mp he
  apply Subtype.ext
  calc
    s.val = Finset.univ.image (pos s) :=
      (Finset.image_orderEmbOfFin_univ s.val s.property).symm
    _ = Finset.univ.image (pos t) := by rw [f]
    _ = t.val := Finset.image_orderEmbOfFin_univ t.val t.property


variable (l : Bool) (w u : Ranks 7) (s : Slots) (x : Fin 15)

private def putRanks (i : Fin 15) : Fin 15 :=
  if h₀ : i.val = 0 then x else
  if h₁ : i.val < 8 then
    let j : Fin 7 := ⟨i.val - 1, by omega⟩
    x.succAbove (if l then highOrder s (w j) else lowOrder s (u j))
  else
    let j : Fin 7 := ⟨i.val - 8, by omega⟩
    x.succAbove (if l then lowOrder s (u j) else highOrder s (w j))

private theorem put_win (j : Fin 7) :
    putRanks l w u s x ((if l then left7 else right7) j) =
      x.succAbove (highOrder s (w j)) := by
  have hl : left7 j = ⟨j.val+1,by omega⟩ := rfl
  have hr : right7 j = ⟨j.val+8,by omega⟩ := rfl
  cases l <;> simp [putRanks,hl,hr,show j.val + 1 < 8 by omega]

private theorem put_lose (j : Fin 7) :
    putRanks l w u s x ((if l then right7 else left7) j) =
      x.succAbove (lowOrder s (u j)) := by
  have hl : left7 j = ⟨j.val+1,by omega⟩ := rfl
  have hr : right7 j = ⟨j.val+8,by omega⟩ := rfl
  cases l <;> simp [putRanks,hl,hr,show j.val + 1 < 8 by omega]

private theorem partition15 (i : Fin 15) :
    i = 0 ∨ i ∈ Set.range (if l then left7 else right7 : Fin 7 ↪ Fin 15) ∨
      i ∈ Set.range (if l then right7 else left7 : Fin 7 ↪ Fin 15) := by
  have h : i = 0 ∨ i ∈ Set.range left7 ∨ i ∈ Set.range right7 := by
    by_cases h₀ : i.val = 0
    · exact Or.inl (Fin.ext h₀)
    by_cases h₁ : i.val < 8
    · refine Or.inr (Or.inl ⟨⟨i.val-1,by omega⟩, Fin.ext ?_⟩)
      change i.val - 1 + 1 = i.val
      omega
    · refine Or.inr (Or.inr ⟨⟨i.val-8,by omega⟩, Fin.ext ?_⟩)
      change i.val - 8 + 8 = i.val
      omega
  cases l
  · exact h.imp_right Or.symm
  · exact h

private theorem put_injective : Function.Injective (putRanks l w u s x) := by
  have hz : putRanks l w u s x 0 = x := rfl
  intro i j
  rcases partition15 l i with rfl|⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases partition15 l j with rfl|⟨b,rfl⟩|⟨b,rfl⟩ <;>
      simp only [hz,put_win,put_lose,Fin.succAbove_right_inj]
  · exact fun _ => True.intro
  · exact fun h => (Fin.succAbove_ne _ _ h.symm).elim
  · exact fun h => (Fin.succAbove_ne _ _ h.symm).elim
  · exact fun h => (Fin.succAbove_ne _ _ h).elim
  · intro h
    rw [w.injective ((high_increasing s).injective h)]
  · exact fun h => (separated s _ _ h).elim
  · exact fun h => (Fin.succAbove_ne _ _ h).elim
  · exact fun h => (separated s _ _ h.symm).elim
  · intro h
    rw [u.injective ((low_increasing s).injective h)]

private def packRanks : Ranks 15 :=
  Equiv.ofBijective (putRanks l w u s x)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨put_injective l w u s x,rfl⟩)


private theorem pack_win :
    compress (if l then left7 else right7) (packRanks l w u s x) = w := by
  apply compress_unique
  intro i j
  change _ ↔ putRanks l w u s x ((if l then left7 else right7) i) ≤
    putRanks l w u s x ((if l then left7 else right7) j)
  rw [put_win,put_win,(Fin.strictMono_succAbove x).le_iff_le,(high_increasing s).le_iff_le]

private theorem pack_lose :
    compress (if l then right7 else left7) (packRanks l w u s x) = u := by
  apply compress_unique
  intro i j
  change _ ↔ putRanks l w u s x ((if l then right7 else left7) i) ≤
    putRanks l w u s x ((if l then right7 else left7) j)
  rw [put_lose,put_lose,(Fin.strictMono_succAbove x).le_iff_le,(low_increasing s).le_iff_le]

private theorem pack_high (j : Fin 7) :
    localAmbient (packRanks l w u s x) (if l then left7 else right7) j.val =
      (x.succAbove (highOrder s j)).val := by
  rw [localAmbient,dite_eq_left j.isLt,pack_win]
  change (putRanks l w u s x ((if l then left7 else right7) (w.symm j))).val = _
  rw [put_win,Equiv.apply_symm_apply]

private theorem pack_low (j : Fin 7) :
    localAmbient (packRanks l w u s x) (if l then right7 else left7) j.val <
      (x.succAbove 13).val := by
  rw [localAmbient,dite_eq_left j.isLt,pack_lose]
  change (putRanks l w u s x ((if l then right7 else left7) (u.symm j))).val < _
  rw [put_lose,Equiv.apply_symm_apply]
  exact Fin.strictMono_succAbove x (Fin.castSucc_lt_last _)

/-- The orientation is determined by which side attained the largest
rank before the insertion. -/
private theorem tag_unique {l' : Bool} {w' u' : Ranks 7} {s' : Slots}
    (h : packRanks l w u s x = packRanks l' w' u' s' x) : l = l' := by
  by_contra ne
  have side : (if l then left7 else right7) = (if l' then right7 else left7) := by
    cases l <;> cases l' <;> first | rfl | exact (ne rfl).elim
  have e := pack_high l w u s x 6
  rw [h,side] at e
  exact (pack_low l' w' u' s' x 6).ne e

private def dealMap : Bool × Ranks 7 × Ranks 7 × Slots × Fin 15 → Ranks 15
  | (b,r,t,d,y) => packRanks b r t d y

private theorem dealMap_inj : Function.Injective dealMap := by
  rintro ⟨b,r,t,d,y⟩ ⟨b',r',t',d',y'⟩ h
  change packRanks b r t d y = packRanks b' r' t' d' y' at h
  have ex : y = y' := congrArg (fun q : Ranks 15 => q 0) h
  subst y'
  have eb := tag_unique b r t d y h
  subst b'
  have er : r = r' := by
    have e := pack_win b r t d y
    rw [h,pack_win] at e
    exact e.symm
  have et : t = t' := by
    have e := pack_lose b r t d y
    rw [h,pack_lose] at e
    exact e.symm
  have ed : d = d' := by
    apply high_injective
    funext j
    have e := pack_high b r t d y j
    rw [h,pack_high] at e
    exact Fin.succAbove_right_inj.mp (Fin.ext e.symm)
  rw [er,et,ed]


private theorem product_card {α β : Type} [Fintype α] [Fintype β] {m n : ℕ}
    (a : Fintype.card α = m) (b : Fintype.card β = n) :
    Fintype.card (α × β) = m * n := by
  rw [Fintype.card_prod,a,b]

private theorem ranks_card (n : ℕ) : Fintype.card (Ranks n) = n.factorial := by
  unfold Ranks
  rw [Fintype.card_perm,Fintype.card_fin]

private theorem dealMap_card :
    Fintype.card (Bool × Ranks 7 × Ranks 7 × Slots × Fin 15) = Fintype.card (Ranks 15) := by
  exact (product_card Fintype.card_bool (product_card (ranks_card 7)
    (product_card (ranks_card 7) (product_card slots_card (Fintype.card_fin 15))))).trans
    ((show 2 * (Nat.factorial 7 * (Nat.factorial 7 * (1716 * 15))) = Nat.factorial 15
      by decide +kernel).trans (ranks_card 15).symm)

/-- A unique representation of each rank permutation by its winning
side, two internal orders (winner first), six positions and free rank. -/
def deal : (Bool × Ranks 7 × Ranks 7 × Slots × Fin 15) ≃ Ranks 15 :=
  Equiv.ofBijective dealMap ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨dealMap_inj,dealMap_card⟩)

theorem deal_free : deal (l,w,u,s,x) 0 = x := rfl

theorem deal_winner :
    compress (if l then left7 else right7) (deal (l,w,u,s,x)) = w :=
  pack_win l w u s x

theorem deal_loser :
    compress (if l then right7 else left7) (deal (l,w,u,s,x)) = u :=
  pack_lose l w u s x

theorem deal_win_rank (k : ℕ) (hk : k < 7) :
    localAmbient (deal (l,w,u,s,x)) (if l then left7 else right7) k =
      (x.succAbove (if h : k < 6 then (pos s ⟨k,h⟩).castSucc else 13)).val :=
  pack_high l w u s x ⟨k,hk⟩

theorem deal_lose_rank (k : ℕ) (hk : k < 7) :
    localAmbient (deal (l,w,u,s,x)) (if l then right7 else left7) k <
      (x.succAbove 13).val :=
  pack_low l w u s x ⟨k,hk⟩

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation

