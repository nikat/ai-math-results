import HeapBounds.Census

/-!
The fifteen physical positions used by one scheduled comparison. The
original indices of the children are fixed here, independently of how
allocation chose them. Changes within the fifteen positions cannot alter
the other sevens or any other valid free key.
-/
namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
noncomputable section

variable {k i : ℕ} {a b : Fin (2^k)}

def freeSite (hi : i < 2^k/16) : Fin (2^k-1) := ⟨2^k/16 + i - 1, by omega⟩

theorem freeSite_value (σ : Sample k) (hi : i < 2^k/16) :
    (σ (freeSite hi)).val = value σ (2^k/16 + i - 1) := by
  rw [value,dite_eq_left (show 2^k/16 + i - 1 < 2^k - 1 by omega)]
  rfl

theorem freeSite_ne_block (hi : i < 2^k/16) (ha : a.val < 2^k/8) (j : Fin 7) :
    freeSite hi ≠ block k a ha j := by
  intro h
  have e : 2^k/16 + i - 1 = position (2^k/8) a.val j.val := congrArg Fin.val h
  unfold position at e
  split_ifs at e <;> omega

theorem freeSite_ne {j : ℕ} (hi : i < 2^k/16) (hj : j < 2^k/16) (ne : i ≠ j) :
    freeSite hi ≠ freeSite hj := by
  intro h
  have e : 2^k/16 + i - 1 = 2^k/16 + j - 1 := congrArg Fin.val h
  omega

/-- Local index zero is the extra key, then come the two groups of seven. -/
def sites (hi : i < 2^k/16) (ha : a.val < 2^k/8) (hb : b.val < 2^k/8) (hne : a ≠ b) :
    Fin 15 ↪ Fin (2^k-1) where
  toFun j :=
    if h : j.val = 0 then freeSite hi
    else if u : j.val < 8 then block k a ha ⟨j.val - 1, by omega⟩
    else block k b hb ⟨j.val - 8, by omega⟩
  inj' := by
    intro x y e
    apply Fin.ext
    dsimp only at e
    split_ifs at e
    · omega
    · exact (freeSite_ne_block hi ha _ e).elim
    · exact (freeSite_ne_block hi hb _ e).elim
    · exact (freeSite_ne_block hi ha _ e.symm).elim
    · have h : x.val - 1 = y.val - 1 := congrArg Fin.val ((block k a ha).injective e)
      omega
    · exact (block_disjoint ha hb hne _ _ e).elim
    · exact (freeSite_ne_block hi hb _ e.symm).elim
    · exact (block_disjoint ha hb hne _ _ e.symm).elim
    · have h : x.val - 8 = y.val - 8 := congrArg Fin.val ((block k b hb).injective e)
      omega


theorem sites_zero (hi : i < 2^k/16) (ha : a.val < 2^k/8) (hb : b.val < 2^k/8)
    (hne : a ≠ b) : sites hi ha hb hne 0 = freeSite hi := rfl

theorem sites_left (hi : i < 2^k/16) (ha : a.val < 2^k/8) (hb : b.val < 2^k/8)
    (hne : a ≠ b) (j : Fin 7) :
    sites hi ha hb hne ⟨j.val+1,by omega⟩ = block k a ha j := by
  simp [sites,show j.val + 1 < 8 by omega]

theorem sites_right (hi : i < 2^k/16) (ha : a.val < 2^k/8) (hb : b.val < 2^k/8)
    (hne : a ≠ b) (j : Fin 7) :
    sites hi ha hb hne ⟨j.val+8,by omega⟩ = block k b hb j := by
  simp [sites]


variable {hi : i < 2^k/16} {ha : a.val < 2^k/8} {hb : b.val < 2^k/8} {hne : a ≠ b}

theorem mem_sites {x : Fin (2^k-1)} :
    x ∈ Set.range (sites hi ha hb hne) ↔
      x = freeSite hi ∨ x ∈ Set.range (block k a ha) ∨ x ∈ Set.range (block k b hb) := by
  constructor
  · rintro ⟨j,rfl⟩
    by_cases h : j = 0
    · exact Or.inl (by simp [sites,h])
    by_cases u : j.val < 8
    · exact Or.inr (Or.inl ⟨⟨j.val - 1,by omega⟩,by simp [sites,h,u]⟩)
    · exact Or.inr (Or.inr ⟨⟨j.val - 8,by omega⟩,by simp [sites,h,u]⟩)
  · rintro (rfl|⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ⟨0,sites_zero hi ha hb hne⟩
    · exact ⟨_,sites_left hi ha hb hne j⟩
    · exact ⟨_,sites_right hi ha hb hne j⟩


variable {σ τ : Sample k}

theorem free_outside (h : ∀ x, x ∉ Set.range (sites hi ha hb hne) → σ x = τ x)
    {j : ℕ} (hj : j < 2^k/16) (ji : j ≠ i) :
    value σ (2^k/16 + j - 1) = value τ (2^k/16 + j - 1) := by
  rw [← freeSite_value σ hj, ← freeSite_value τ hj]
  apply congrArg Fin.val
  apply h
  intro hx
  rcases mem_sites.mp hx with eq|⟨x,eq⟩|⟨x,eq⟩
  · exact freeSite_ne hj hi ji eq
  · exact freeSite_ne_block hj ha x eq.symm
  · exact freeSite_ne_block hj hb x eq.symm

theorem block_outside (h : ∀ x, x ∉ Set.range (sites hi ha hb hne) → σ x = τ x)
    {c : Fin (2^k)} (hc : c.val < 2^k/8) (ca : c ≠ a) (cb : c ≠ b) (j : Fin 7) :
    σ (block k c hc j) = τ (block k c hc j) := by
  apply h
  intro hx
  rcases mem_sites.mp hx with eq|⟨x,eq⟩|⟨x,eq⟩
  · exact freeSite_ne_block hi hc j eq.symm
  · exact block_disjoint hc ha ca j x eq.symm
  · exact block_disjoint hc hb cb j x eq.symm

theorem seven_congr {c : Fin (2^k)} (hc : c.val < 2^k/8)
    (e : ∀ j, σ (block k c hc j) = τ (block k c hc j)) : seven σ c = seven τ c := by
  have ec : compress (block k c hc) σ = compress (block k c hc) τ := by
    apply compress_unique
    intro u v
    rw [compress_le,e u,e v]
  have ea : ambient σ c hc = ambient τ c hc := by
    funext r
    unfold ambient
    dsimp only
    rw [ec]
    split
    · rw [e]
    · rfl
  rw [seven,seven,dite_eq_left hc,dite_eq_left hc,ea,ec]

theorem seven_outside (h : ∀ x, x ∉ Set.range (sites hi ha hb hne) → σ x = τ x)
    {c : Fin (2^k)} (ca : c ≠ a) (cb : c ≠ b) : seven σ c = seven τ c := by
  by_cases hc : c.val < 2^k/8
  · exact seven_congr hc (block_outside h hc ca cb)
  · simp [seven,hc]

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation

