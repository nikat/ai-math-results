import HeapBounds.SiftJoin
import HeapBounds.FiniteOpt

/-! A perfect-tree certificate with a smaller, integral allowance. -/
namespace HeapBounds.Sift
open HeapBounds.Tree Filter Topology

theorem full {t : Tree} {k : ℕ} (h : Perfect k t) : Complete k t := by
  induction h with
  | zero => exact .zero
  | step _ r a _ => exact .left a r

theorem optimal {t : Tree} {k n : ℕ} (ht : Perfect k t) (ft : Fits n t) :
    Budget n t (optCost (2^k-1)) := by
  obtain ⟨p,⟨_,s,hs,fs,len,g⟩,eq,_⟩ := optCost_min (2^k-1)
  have count : s.keys.length + 1 = 2^k := by
    rw [len,Nat.sub_add_cancel (Nat.two_pow_pos k)]
  obtain ⟨q,hq,cost⟩ := embed_perfect_eq (hs.perfect_of_count count) ht
    (by rw [len]; exact fs) ft (p:=p) (by rw [len]; exact g)
  exact ⟨q,hq,by rw [cost,len,eq]⟩

private theorem step_bound (k : ℕ) :
    optCost (2^(k+1)-1) ≤ 2 * optCost (2^k-1) + price k := by
  obtain ⟨t,ht,ft,len⟩ := perfect_exists (k+1)
  have hc := full ht
  cases ht with
  | @step i x l r a b =>
    have cap : Budget (2^(k+1)-1) (node x l r) (2 * optCost (2^k-1) + price k) := by
      apply combine x (optimal a ft.children.1) (optimal b ft.children.2)
      rw [a.height,b.height,max_self,two_mul]
    obtain ⟨p,hp,c⟩ := cap
    exact (optCost_le ⟨_,_,hc,ft,len,hp⟩).trans c

noncomputable def rate (k : ℕ) : ℝ :=
  (optCost (2^k-1) + reserve k) / (2:ℝ)^k

theorem decreasing : Antitone rate := by
  apply antitone_nat_of_succ_le
  intro k
  have s : (price k:ℝ) + reserve (k+1) ≤ 2*(reserve k:ℝ) := by
    exact_mod_cast reserve_step k
  unfold rate
  rw [pow_succ (2:ℝ) k, div_le_iff₀ (by positivity), ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
  linarith only [step_bound k,s]

theorem rate_limit : Tendsto rate atTop (𝓝 (sInf {c : ℝ | Achievable c})) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le perfect_optCost_limit adjustedOpt_limit
    (fun k => ?_) (fun k => ?_)
  · exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity)
  · unfold rate adjustedOpt
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact add_le_add le_rfl (by exact_mod_cast reserve_le k)

theorem lower (k : ℕ) : sInf {c : ℝ | Achievable c} ≤ rate k :=
  le_of_tendsto rate_limit ((eventually_ge_atTop k).mono (fun _ h => decreasing h))

theorem criterion (b : ℝ) :
    sInf {c : ℝ | Achievable c} < b ↔
    ∃ (k : ℕ) (t : Tree) (p : Prog), Perfect k t ∧ Fits t.keys.length t ∧
      Good t.keys.length t p ∧ mean t.keys.length p + reserve k < b * (2:ℝ)^k := by
  constructor
  · intro hb
    obtain ⟨k,hk⟩ := (rate_limit.eventually (gt_mem_nhds hb)).exists
    obtain ⟨t,ht,ft,len⟩ := perfect_exists k
    obtain ⟨p,g,c⟩ := optimal ht ft
    refine ⟨k,t,p,ht,?_⟩
    rw [len]
    exact ⟨ft,g,lt_of_le_of_lt (add_le_add c le_rfl) ((div_lt_iff₀ (by positivity)).mp hk)⟩
  · rintro ⟨k,t,p,ht,ft,g,c⟩
    have len : t.keys.length = 2^k-1 := by have := ht.count; omega
    rw [len] at ft g c
    have le := optCost_le (p:=p) ⟨k,t,full ht,ft,len,g⟩
    exact lt_of_le_of_lt (lower k) ((div_lt_iff₀ (by positivity)).mpr
      (lt_of_le_of_lt (add_le_add le le_rfl) c))

end HeapBounds.Sift
