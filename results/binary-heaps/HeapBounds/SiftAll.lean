import HeapBounds.SiftRate
import HeapBounds.PerfectCost

/-! The linear term saved on each perfect side pays for finding
the path. Only its binary search and a bounded error remain. -/
namespace HeapBounds.Sift
open HeapBounds.Tree Truncation.Concrete Filter

noncomputable def extra (B : ℝ) (h : ℕ) := (h:ℝ)*(B+bits h+1)

private theorem extra_step (B : ℝ) (h : ℕ) :
    extra B h + (B+bits (h+1)+1) ≤ extra B (h+1) := by
  have le : (bits h:ℝ) ≤ bits (h+1) := by exact_mod_cast bits_mono (Nat.le_succ h)
  unfold extra
  rw [Nat.cast_succ]
  linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg (α:=ℝ) h)]

private theorem price_le {h j : ℕ} (hj : j ≤ h+1) :
    (price j:ℝ) ≤ h+1+(bits (h+1):ℝ) := by
  unfold price
  exact_mod_cast Nat.add_le_add hj (bits_mono hj)

private theorem transfer {a B : ℝ} (pos : 0 ≤ a)
    (cap : ∀ k : ℕ, optCost (2^k-1) ≤ a * ((2^k-1:ℕ):ℝ) - k + B)
    {h n : ℕ} {t : Tree} (tree : Complete h t) (ft : Fits n t) :
    Budget n t (a * t.keys.length + extra B h) := by
  have exact_side {k : ℕ} {u : Tree} (p : Perfect k u) (f : Fits n u) :
      Budget n u (a*u.keys.length-k+B) := by
    have count : u.keys.length = 2^k-1 := by have := p.count; omega
    apply (optimal p f).mono
    rw [count]
    exact cap k
  induction tree with
  | zero =>
    refine ⟨.pure nil,fun _ => ⟨rfl,.refl _,trivial,trivial⟩,?_⟩
    simp [mean,Prog.cost,keys,extra]
  | @tip x =>
    refine ⟨.pure (node x nil nil),fun _ => ⟨rfl,.refl _,by simp [Prog.run,Heap,keys],trivial⟩,?_⟩
    simpa [mean,Prog.cost,keys,extra] using pos
  | @left i x l r cl pr ih =>
    apply combine x (ih ft.children.1) (exact_side pr ft.children.2)
    have hp := price_le (h:=i) (j:=max l.ht r.ht)
      (max_le cl.size.1 (by rw [pr.height]; omega))
    simp only [keys,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one]
    linarith only [extra_step B i,hp,pos]
  | @right i x l r pl cr ih =>
    apply combine x (exact_side pl ft.children.1) (ih ft.children.2)
    have hp := price_le (h:=i) (j:=max l.ht r.ht)
      (max_le (by rw [pl.height]) cr.size.1)
    simp only [keys,List.length_cons,List.length_append,Nat.cast_add,Nat.cast_one]
    linarith only [extra_step B i,hp,pos]

/-- Absorb the finitely many omitted perfect sizes into a single constant. -/
theorem uniform :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ,
      optCost (2^k-1) ≤ coefficient * ((2^k-1:ℕ):ℝ) - k + B := by
  obtain ⟨b,hb⟩ := PerfectCost.second_term
  obtain ⟨N,large⟩ := eventually_atTop.1 hb
  let err := fun k : ℕ => optCost (2^k-1) - coefficient * ((2^k-1:ℕ):ℝ) + k
  obtain ⟨d,hd⟩ := ((Set.finite_Iic N).image err).bddAbove
  refine ⟨max 0 (max d (b+1)),le_max_left ..,fun k => ?_⟩
  have lo := le_max_right (0:ℝ) (max d (b+1))
  by_cases sm : k ≤ N
  · have hj : err k ≤ d := hd ⟨k,sm,rfl⟩
    unfold err at hj
    linarith only [hj,lo,le_max_left d (b+1)]
  · cases k with
    | zero => omega
    | succ i =>
      obtain ⟨p,good,c⟩ := large i (by omega)
      rw [Nat.cast_succ]
      linarith only [optCost_le good,(abs_le.mp c).2,lo,le_max_right d (b+1)]

theorem all_sizes :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ∃ p : Prog, AdmissibleAt n p ∧
      mean n p ≤ coefficient * (n:ℝ) + extra B (n+1).log2 := by
  obtain ⟨B,hB,h⟩ := uniform
  refine ⟨B,hB,fun n => ?_⟩
  obtain ⟨t,c,k⟩ := complete_interval (n+1).log2 0 n
    (Nat.log2_self_le (Nat.succ_ne_zero n)) Nat.lt_log2_self.le
  have len : t.keys.length = n := by rw [k,List.length_range']
  have ft : Fits n t := by
    rw [Fits,k]
    refine ⟨List.nodup_range' 1,?_⟩
    intro x hx
    obtain ⟨j,hj,e⟩ := List.mem_range'.mp hx
    simpa [e] using hj
  have pos : 0 ≤ coefficient := by linarith only [ShortGrid.enclosure.1]
  obtain ⟨p,g,cost⟩ := transfer pos h c ft
  rw [len] at cost
  exact ⟨p,⟨_,_,c,ft,len,g⟩,cost⟩

end HeapBounds.Sift
