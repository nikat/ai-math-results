import HeapBounds.SmallBatches
import HeapBounds.SmallFields

/-! The 240 by 9 by 16 table follows from the sixteen one-state
observations and the verified integer low kernel. -/
namespace HeapBounds.Truncation.Concrete.Count.Roll.Small
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
set_option Elab.async false

theorem all_rows {i : ℕ} (hi : i < 240) : validRow i = true := by
  have g : (List.range 12).all group = true := by
    rw [show List.range 12 = [0,1,2,3,4,5,6,7,8,9,10,11] by rfl]
    simp only [List.all_cons,List.all_nil,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9,g10,g11,Bool.and_self]
  have e := List.all_eq_true.mp g (i/20) (List.mem_range.mpr (by omega))
  apply List.all_eq_true.mp e
  exact List.mem_map.mpr ⟨i%20,List.mem_range.mpr (by omega),by omega⟩

theorem step_digit {j : ℕ} (hj : j < 240) (z : Pay) (i : ℕ) (hi : i < 8) :
    ∃ r, generate 35280 j = some r ∧ (∀ p ∈ r, p.1 < 240) ∧
      dot (fun k => digit (packed k z) i) r = 2352 * digit (packed j z) (i+1) := by
  have a := all_rows hj
  unfold validRow at a
  cases h : generate 35280 j with
  | none => rw [h] at a; contradiction
  | some r =>
    rw [h] at a
    simp only [Bool.and_eq_true,Nat.beq_eq] at a
    have sr : size r = 35280 := a.1.1.1
    have hr (p : ℕ × ℕ) (h : p ∈ r) : p.1 < 240 :=
      of_decide_eq_true (List.all_eq_true.mp a.1.1.2 p h)
    refine ⟨r,rfl,hr,?_⟩
    have he := Nat.beq_eq.mp (List.all_eq_true.mp a.2 z (covers z))
    have lowBound : ∀ p ∈ r, ∀ k ≤ i, digit (packed p.1 z) k ≤ bound := by
      intro p hp k hk
      exact (bounds (all_rows (hr p hp)) z).2 k (by omega)
    have upperBound : ∀ p ∈ [(j,2352)], ∀ k ≤ i, digit (packed p.1 z/span) k ≤ bound := by
      intro p hp k hk
      obtain rfl := List.mem_singleton.mp hp
      rw [← digit_succ]
      exact (bounds (all_rows hj) z).2 _ (by omega)
    rw [← dot_digit _ (fun k => packed k z) i sr.le lowBound,← digit_mod _ _ hi,he,digit_succ]
    have upper := dot_digit [(j,2352)] (fun k => packed k z/span) i
      (by simp [size,dot]) upperBound
    simpa only [dot,add_zero] using upper

theorem dot_total (r : Row) (f : ℕ → ℕ) (p : X → ℝ) (v : ℝ)
    (e : ∀ j < 240, (f j:ℝ) = v*p (unrank j)) (hr : ∀ a ∈ r, a.1 < 240) :
    (dot f r : ℝ) = v*total p r := by
  induction r with
  | nil => simp [dot,total]
  | cons a r ih =>
    rcases a with ⟨j,w⟩
    have m := hr (j,w) List.mem_cons_self
    rw [dot,total,Nat.cast_add,Nat.cast_mul,e j m,ih (fun b hb => hr b (List.mem_cons_of_mem _ hb))]
    ring

theorem trajectory (z : Pay) (i : ℕ) (hi : i ≤ 8) (j : ℕ) (hj : j < 240) :
    (digit (packed j z) i : ℝ) = (scale:ℝ)*15^i * amount (unrank j) i z := by
  induction i generalizing j with
  | zero =>
    have e : (digit (packed j z) 0 : ℝ) = (data j z:ℝ) := by
      exact_mod_cast (bounds (all_rows hj) z).1
    rw [e,correct j hj z,pow_zero,mul_one]
    rfl
  | succ i ih =>
    obtain ⟨r,h,hr,a⟩ := step_digit hj z i hi
    let p := walk (low fifteen) (pay z) i
    have e := dot_total r (fun k => digit (packed k z) i) p ((scale:ℝ)*15^i)
      (ih (by omega)) hr
    rw [generated h,a,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at e
    change _ = _ * (low fifteen (unrank j)).eval p
    rw [pow_succ]
    linarith only [e]

theorem sound (x : X) (h : index x < 240) (i : ℕ) (hi : i ≤ 8) (z : Pay) :
    (cost (index x) i z : ℝ) = denom * amount x i z := by
  unfold cost denom
  push_cast
  rw [trajectory z i hi (index x) h,inverse x h]
  have e : (15:ℝ)^8 = 15^i * 15^(8-i) := by rw [← pow_add,Nat.add_sub_of_le hi]
  norm_num at e
  rw [e]
  ring

end
end HeapBounds.Truncation.Concrete.Count.Roll.Small

#print axioms HeapBounds.Truncation.Concrete.Count.Roll.Small.sound
