import HeapBounds.Relabel
import HeapBounds.Shape
import HeapBounds.Transfer
namespace HeapBounds
open HeapBounds.Tree Finset

/-- A linear upper bound uniform in the input size. Both the program and
the initial labelling may depend on n. -/
def Achievable (c : ℝ) : Prop :=
  ∃ D : ℝ, ∀ n : ℕ, ∃ (h : ℕ) (t : Tree) (p : Prog),
    Complete h t ∧ Fits n t ∧ t.keys.length = n ∧ Good n t p ∧
    mean n p ≤ c * n + D

/-- A finite witness at one perfect size, including the cost allowance
for merging all subsequent perfect levels. -/
def PerfectRate (c : ℝ) : Prop :=
  ∃ (k : ℕ) (t : Tree) (p : Prog), Perfect k t ∧ Fits t.keys.length t ∧
    Good t.keys.length t p ∧
    mean t.keys.length p + 2 * ((k : ℝ) + 1) ≤ c * (2 : ℝ)^k

/-- The endpoints of the complete-tree size interval are both perfect. -/
theorem Complete.perfect_endpoints {h : ℕ} {t : Tree} (a : Complete h t) :
    (t.keys.length + 1 = 2^h → Perfect h t) ∧
    (t.keys.length + 1 = 2^(h+1) → Perfect (h+1) t) := by
  induction a with
  | zero => exact ⟨fun _ => .zero, by simp [keys]⟩
  | tip => exact ⟨by simp [keys], fun _ => .step .zero .zero⟩
  | @left h x l r hl hr ih =>
    have c := hr.count
    have high := hl.size.2.2
    have pos := Nat.two_pow_pos h
    simp only [keys,List.length_cons,List.length_append,pow_succ] at high ⊢
    exact ⟨fun eq => .step (ih.1 (by omega)) hr, fun eq => by omega⟩
  | @right h x l r hl hr ih =>
    have c := hl.count
    have low := hr.size.2.1
    have pos := Nat.two_pow_pos h
    simp only [keys,List.length_cons,List.length_append,pow_succ] at c ⊢
    exact ⟨fun eq => by omega, fun eq => .step hl (ih.2 (by rw [pow_succ]; omega))⟩

theorem Complete.perfect_of_count {h k : ℕ} {t : Tree} (a : Complete h t)
    (e : t.keys.length + 1 = 2^k) : Perfect k t := by
  have lo := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    (a.size.2.1.trans_eq e)
  have hi := (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
    (e.symm.trans_le a.size.2.2)
  have hk : k = h ∨ k = h+1 := by omega
  rcases hk with rfl | rfl
  · exact a.perfect_endpoints.1 e
  · exact a.perfect_endpoints.2 e

theorem PerfectRate.nonneg {c : ℝ} (r : PerfectRate c) : 0 ≤ c := by
  obtain ⟨k,t,p,_,_,_,h⟩ := r
  apply nonneg_of_mul_nonneg_left _ (show 0 < (2 : ℝ)^k by positivity)
  apply le_trans _ h
  apply add_nonneg _ (by positivity)
  unfold mean
  exact div_nonneg (sum_nonneg (fun _ _ => by positivity)) (by positivity)

/-- The local witness can be reused on every choice of labels. -/
theorem PerfectRate.packet {c : ℝ} (r : PerfectRate c) : ∃ k, Packet k c := by
  obtain ⟨k,s,p,hs,fs,g,b⟩ := r
  refine ⟨k,?_⟩
  intro n t ht ft
  obtain ⟨q,gq,eq⟩ := embed_perfect_eq hs ht fs ft g
  have count : (t.keys.length : ℝ) + 1 = (2 : ℝ)^k := by exact_mod_cast ht.count
  refine ⟨q,gq,?_⟩
  rw [eq,count]
  exact le_sub_iff_add_le.mpr b

theorem PerfectRate.achievable {c : ℝ} (r : PerfectRate c) : Achievable c := by
  obtain ⟨k,a⟩ := r.packet
  refine ⟨boundary k,?_⟩
  intro n
  obtain ⟨h,t,ht,ft,len⟩ := complete_exists n
  obtain ⟨p,gp,cost⟩ := lift_all a r.nonneg n ht ft
  refine ⟨h,t,p,ht,ft,len,gp,?_⟩
  rwa [len] at cost

theorem height_sq_le_dyadic {k : ℕ} (hk : 4 ≤ k) : (k : ℝ)^2 ≤ (2 : ℝ)^k := by
  induction hk with
  | refl => norm_num
  | @step k h ih =>
    have h' : (4 : ℝ) ≤ k := by exact_mod_cast h
    rw [Nat.cast_succ, pow_succ (2 : ℝ) k]
    nlinarith [sq_nonneg ((k : ℝ) - 2)]

/-- Absorb any fixed overhead and the linear-in-height allowance at a
sufficiently large perfect size. -/
theorem absorb_at_height (D : ℝ) {δ : ℝ} (hδ : 0 < δ) (K : ℕ) :
    ∃ k : ℕ, K ≤ k ∧ D + 2 * ((k : ℝ) + 1) ≤ δ * (2 : ℝ)^k := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max (max (K : ℝ) 4) (max (D + 4) (3 / δ)))
  obtain ⟨⟨hkK,hk4⟩,hkD,hkδ⟩ := by
    simp only [max_lt_iff] at hk
    exact hk
  have h4 : 4 ≤ k := by exact_mod_cast hk4.le
  have hm := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp hkδ).le
    (Nat.cast_nonneg (α := ℝ) k)
  refine ⟨k,by exact_mod_cast hkK.le,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (height_sq_le_dyadic h4) hδ.le)
  linarith

/-- Any rate strictly above an achievable coefficient has a finite
witness, even if the witness is required to be arbitrarily large. -/
theorem Achievable.approx_above {c d : ℝ} (hc : Achievable c) (hcd : c < d) (K : ℕ) :
    ∃ (k : ℕ) (t : Tree) (p : Prog), K ≤ k ∧ Perfect k t ∧ Fits t.keys.length t ∧
      Good t.keys.length t p ∧
      mean t.keys.length p + 2 * ((k : ℝ) + 1) ≤ d * (2 : ℝ)^k := by
  obtain ⟨D,a⟩ := hc
  obtain ⟨k,hk,b⟩ := absorb_at_height (D-c) (sub_pos.mpr hcd) K
  obtain ⟨h,t,p,ht,ft,len,gp,cost⟩ := a (2^k-1)
  have count : t.keys.length + 1 = 2^k := by
    rw [len,Nat.sub_add_cancel (Nat.two_pow_pos k)]
  have count' : (t.keys.length : ℝ) + 1 = (2 : ℝ)^k := by exact_mod_cast count
  rw [← len] at ft gp cost
  refine ⟨k,t,p,hk,ht.perfect_of_count count,ft,gp,?_⟩
  linarith [congrArg (c * ·) count']

theorem Achievable.approx {c d : ℝ} (hc : Achievable c) (hcd : c < d) : PerfectRate d := by
  obtain ⟨k,t,p,_,a⟩ := hc.approx_above hcd 0
  exact ⟨k,t,p,a⟩

theorem Achievable.nonneg {c : ℝ} (hc : Achievable c) : 0 ≤ c :=
  le_of_forall_gt_imp_ge_of_dense (fun _ h => (hc.approx h).nonneg)

/-- Height zero gives a simple nonemptiness witness. -/
theorem perfectRate_four : PerfectRate 4 := by
  obtain ⟨t,ht,ft,len⟩ := perfect_exists 0
  obtain ⟨p,gp,b⟩ := fallback t.keys.length t
  rw [← len] at ft
  refine ⟨0,t,p,ht,ft,gp,?_⟩
  rw [ht.height] at b
  norm_num at b ⊢
  linarith

theorem perfectRate_bddBelow : BddBelow {c : ℝ | PerfectRate c} :=
  ⟨0,fun _ h => PerfectRate.nonneg h⟩

theorem achievable_bddBelow : BddBelow {c : ℝ | Achievable c} :=
  ⟨0,fun _ h => Achievable.nonneg h⟩

/-- The infimum over arbitrary comparison programs with a uniform
additive term equals the infimum of the adjusted finite perfect costs.
The equality does not assert attainment of either infimum. -/
theorem variational :
    sInf {c : ℝ | Achievable c} = sInf {c : ℝ | PerfectRate c} := by
  apply le_antisymm
  · apply le_csInf ⟨4,perfectRate_four⟩
    intro c hc
    exact csInf_le achievable_bddBelow (PerfectRate.achievable hc)
  · apply le_csInf ⟨4,perfectRate_four.achievable⟩
    intro c hc
    apply le_of_forall_gt_imp_ge_of_dense
    intro d hd
    exact csInf_le perfectRate_bddBelow (Achievable.approx hc hd)

end HeapBounds

#print axioms HeapBounds.Complete.perfect_of_count
#print axioms HeapBounds.PerfectRate.achievable
#print axioms HeapBounds.Achievable.approx_above
#print axioms HeapBounds.variational
