import HeapBounds.SiftRate

/-! A certificate controls the cost on every size, with only one
remainder tree that may be too small to use the certificate. -/
namespace HeapBounds.Sift
open HeapBounds.Tree

theorem perfect (n : ℕ) {h : ℕ} {t : Tree} (ht : Perfect h t) :
    Budget n t (2*t.keys.length-2*(h:ℝ)) := by
  induction ht with
  | zero => simpa [keys,Tree.ht] using fallback n nil
  | @step i x l r a b ih jh =>
    apply Budget.combine x ih jh
    simp only [keys,List.length_cons,List.length_append,a.height,b.height,max_self]
    push_cast
    linarith

theorem complete (n : ℕ) {h : ℕ} {t : Tree} (ht : Complete h t) :
    Budget n t (2*t.keys.length) := by
  induction ht with
  | zero => simpa using perfect n Perfect.zero
  | tip => simpa [Tree.ht,keys] using fallback n (node _ nil nil)
  | @left i x l r hl hr ih =>
    apply Budget.combine x ih (perfect n hr)
    have u : ((max l.ht r.ht : ℕ):ℝ) ≤ (i:ℝ)+1 := by
      rw [hr.height]
      exact_mod_cast max_le hl.size.1 (Nat.le_succ i)
    simp only [keys,List.length_cons,List.length_append]
    push_cast at u ⊢
    linarith only [u]
  | @right i x l r hl hr ih =>
    apply Budget.combine x (perfect n hl) ih
    have u : ((max l.ht r.ht : ℕ):ℝ) ≤ (i:ℝ)+1 := by
      rw [hl.height]
      exact_mod_cast max_le le_rfl hr.size.1
    simp only [keys,List.length_cons,List.length_append]
    push_cast at u ⊢
    linarith only [u]

private theorem fits_price {i j h : ℕ} (ii : j ≤ i+1) (hi : i ≤ h) :
    (price j:ℝ) ≤ reserve h := by
  have u : bits j ≤ bits (h+1) := bits_mono (Nat.le_trans ii (Nat.succ_le_succ hi))
  have v := bits_succ h
  exact_mod_cast (show price j ≤ reserve h by unfold reserve price; omega)

noncomputable def remainder (k : ℕ) (c : ℝ) : ℝ := max (2-c) 0 * 2^(k+1)

theorem finite_transfer {k : ℕ} {c : ℝ} (p : rate k ≤ c)
    (n : ℕ) {h : ℕ} {t : Tree} (ht : Complete h t) (hn : Fits n t) :
    Budget n t (c*t.keys.length+remainder k c) := by
  have base : ∀ {i : ℕ} {s : Tree}, Complete i s → i ≤ k →
      Budget n s (c*s.keys.length+remainder k c) := by
    intro i s hs hi
    apply (complete n hs).mono
    have cap : s.keys.length ≤ 2^(k+1) :=
      (Nat.le_succ _).trans (hs.size.2.2.trans
        (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hi)))
    have u : (s.keys.length:ℝ) ≤ (2:ℝ)^(k+1) := by exact_mod_cast cap
    unfold remainder
    have step := mul_le_mul (le_max_left (2-c) 0) u
      (Nat.cast_nonneg _) (le_max_right _ _)
    linarith only [step]
  have side {i : ℕ} {s : Tree} (a : Perfect i s) (hi : k ≤ i) (f : Fits n s) :
      Budget n s (c*(s.keys.length+1)-reserve i) := by
    apply (optimal a f).mono
    have cnt : (s.keys.length:ℝ)+1 = (2:ℝ)^i := by exact_mod_cast a.count
    rw [cnt,le_sub_iff_add_le]
    exact (div_le_iff₀ (by positivity)).mp ((decreasing hi).trans p)
  induction ht with
  | zero => exact base .zero (Nat.zero_le _)
  | tip => exact base .tip (Nat.zero_le _)
  | @left i x l r hl hr ih =>
    by_cases small : i < k
    · exact base (.left hl hr) small
    apply combine x (ih hn.children.1) (side hr (le_of_not_gt small) hn.children.2)
    have u := fits_price (i:=i) (j:=max l.ht r.ht)
      (max_le hl.size.1 (by rw [hr.height]; omega)) (Nat.le_refl _)
    simp only [keys,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one]
    linarith only [u]
  | @right i x l r hl hr ih =>
    by_cases small : i < k
    · exact base (.right hl hr) small
    apply combine x (side hl (by omega) hn.children.1) (ih hn.children.2)
    have u := fits_price (i:=i) (j:=max l.ht r.ht)
      (max_le (by rw [hl.height]) hr.size.1) (Nat.le_succ _)
    simp only [keys,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one]
    linarith only [u]

theorem rate_of_program {k : ℕ} {s : Tree} {p : Prog} {c : ℝ}
    (hs : Perfect k s) (fs : Fits s.keys.length s) (g : Good s.keys.length s p)
    (hm : mean s.keys.length p+reserve k ≤ c*2^k) : rate k ≤ c := by
  have len : s.keys.length = 2^k-1 := by have := hs.count; omega
  rw [len] at fs g hm
  have a := optCost_le (p:=p) ⟨_,_,full hs,fs,len,g⟩
  exact (div_le_iff₀ (by positivity)).mpr (le_trans (add_le_add a le_rfl) hm)

theorem reuse {k : ℕ} {s : Tree} {p : Prog} {c : ℝ} (hc : 3/2 ≤ c)
    (hs : Perfect k s) (fs : Fits s.keys.length s) (g : Good s.keys.length s p)
    (hm : mean s.keys.length p+reserve k ≤ c*2^k) :
    ∀ n : ℕ, ∃ (h : ℕ) (t : Tree) (q : Prog), Complete h t ∧ Fits n t ∧
      t.keys.length = n ∧ Good n t q ∧ mean n q ≤ c*n+2^k := by
  intro n
  obtain ⟨h,t,ht,ft,len⟩ := complete_exists n
  obtain ⟨q,gq,cost⟩ := finite_transfer (rate_of_program hs fs g hm) n ht ft
  rw [len] at cost
  refine ⟨h,t,q,ht,ft,len,gq,?_⟩
  have u : max (2-c) 0 ≤ 1/2 := max_le (by linarith only [hc]) (by norm_num)
  unfold remainder at cost
  rw [pow_succ] at cost
  linarith only [cost,mul_le_mul_of_nonneg_right u (show 0 ≤ (2:ℝ)^k by positivity)]

end HeapBounds.Sift
