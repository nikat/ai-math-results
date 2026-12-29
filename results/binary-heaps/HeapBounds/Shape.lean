import HeapBounds.Model

/-! Existence of the left-complete shapes in the comparison model.
The preorder labels of each constructed subtree form a contiguous interval. -/
namespace HeapBounds
open HeapBounds.Tree

private theorem join_interval {start a b n : ℕ} {l r : Tree}
    (hl : l.keys = List.range' (start+1) a)
    (hr : r.keys = List.range' (start+1+a) b)
    (hn : n = a+b+1) : (node start l r).keys = List.range' start n := by
  rw [keys, hl, hr, List.range'_append_1, hn, List.range'_succ]

theorem perfect_interval (h start : ℕ) :
    ∃ t, Perfect h t ∧ t.keys = List.range' start (2^h - 1) := by
  induction h generalizing start with
  | zero => exact ⟨nil, .zero, rfl⟩
  | succ h ih =>
    obtain ⟨l,pl,kl⟩ := ih (start+1)
    obtain ⟨r,pr,kr⟩ := ih (start+1+(2^h - 1))
    refine ⟨node start l r, .step pl pr, join_interval kl kr ?_⟩
    have : 0 < 2^h := Nat.two_pow_pos h
    rw [pow_succ]
    omega

/-- Fill the bottom row of the left subtree before using the right subtree. -/
theorem complete_interval (h start n : ℕ) (lo : 2^h ≤ n+1) (hi : n+1 ≤ 2^(h+1)) :
    ∃ t, Complete h t ∧ t.keys = List.range' start n := by
  induction h generalizing start n with
  | zero =>
    have hn : n = 0 ∨ n = 1 := by norm_num at hi; omega
    rcases hn with rfl | rfl
    · exact ⟨nil, .zero, rfl⟩
    · exact ⟨node start nil nil, .tip, rfl⟩
  | succ h ih =>
    have pos : 0 < 2^h := Nat.two_pow_pos h
    rw [pow_succ] at lo
    rw [pow_succ, pow_succ] at hi
    by_cases side : n+1 ≤ 3*2^h
    · obtain ⟨l,cl,kl⟩ := ih (start+1) (n-2^h) (by omega) (by rw [pow_succ]; omega)
      obtain ⟨r,pr,kr⟩ := perfect_interval h (start+1+(n-2^h))
      exact ⟨node start l r, .left cl pr, join_interval kl kr (by omega)⟩
    · obtain ⟨l,pl,kl⟩ := perfect_interval (h+1) (start+1)
      obtain ⟨r,cr,kr⟩ := ih (start+1+(2^(h+1)-1)) (n-2^(h+1))
        (by rw [pow_succ]; omega) (by rw [pow_succ]; omega)
      exact ⟨node start l r, .right pl cr, join_interval kl kr (by rw [pow_succ]; omega)⟩

private theorem fits_interval {t : Tree} {n : ℕ} (k : t.keys = List.range' 0 n) :
    Fits n t ∧ t.keys.length = n := by
  rw [Fits,k,List.length_range']
  refine ⟨⟨List.nodup_range' 1, ?_⟩, rfl⟩
  intro i hi
  obtain ⟨j,hj,e⟩ := List.mem_range'.mp hi
  simpa [e] using hj

theorem perfect_exists (h : ℕ) :
    ∃ t, Perfect h t ∧ Fits (2^h-1) t ∧ t.keys.length = 2^h-1 := by
  obtain ⟨t,p,k⟩ := perfect_interval h 0
  exact ⟨t,p,fits_interval k⟩

theorem complete_exists (n : ℕ) :
    ∃ h t, Complete h t ∧ Fits n t ∧ t.keys.length = n := by
  obtain ⟨t,p,k⟩ := complete_interval (n+1).log2 0 n
    (Nat.log2_self_le (Nat.succ_ne_zero n)) Nat.lt_log2_self.le
  exact ⟨_,t,p,fits_interval k⟩

end HeapBounds
