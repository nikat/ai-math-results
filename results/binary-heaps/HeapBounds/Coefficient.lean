import HeapBounds.Frontier

/-!
# Coefficient functionals on scores

Distinct powers are eigenvectors of dilation with distinct eigenvalues.
A separating linear functional on the space of all real functions therefore
recovers each coefficient. Its values on non-polynomial inputs are immaterial.
-/

namespace HeapBounds.Inventory.Lower.ThirtyOne.Score
noncomputable section

private abbrev Space := ℝ → ℝ

private def mono (i : ℕ) : Space := fun q => q^i

private def others (i : ℕ) : Set Space := {f | ∃ j, i ≠ j ∧ f = mono j}

private def dil : Space →ₗ[ℝ] Space where
  toFun f q := f (2*q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem dil_mono (i : ℕ) : dil (mono i) = (2:ℝ)^i • mono i := by
  funext q
  exact mul_pow _ _ _

private theorem independent (i : ℕ) : mono i ∉ Submodule.span ℝ (others i) := by
  classical
  intro h
  obtain ⟨s,hs,mem⟩ := Submodule.mem_span_finite_of_mem_span h
  clear h
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.coe_empty,Submodule.span_empty,Submodule.mem_bot] at mem
    have h := congrFun mem 1
    simp [mono] at h
  | @insert f s _ ih =>
    obtain ⟨j,ne,rfl⟩ := hs (Finset.mem_insert_self f s)
    have hsub : (s : Set Space) ⊆ others i := fun _ h => hs (Finset.mem_insert_of_mem h)
    rw [Finset.coe_insert,Submodule.mem_span_insert] at mem
    obtain ⟨a,z,hz,h⟩ := mem
    have hstable : dil z ∈ Submodule.span ℝ (s : Set Space) := by
      clear h
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨k,_,rfl⟩ := hsub hx
        rw [dil_mono]
        exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
      | zero => rw [map_zero]; exact Submodule.zero_mem _
      | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    have hn : (2:ℝ)^i - 2^j ≠ 0 :=
      sub_ne_zero.mpr ((pow_right_strictMono₀ (by norm_num : (1:ℝ) < 2)).injective.ne ne)
    have he : ((2:ℝ)^i - 2^j) • mono i = dil z - (2:ℝ)^j • z := by
      have hd := congrArg dil h
      rw [map_add,map_smul,dil_mono,dil_mono] at hd
      rw [sub_smul,hd,h,smul_add,smul_comm a,add_sub_add_left_eq_sub]
    apply ih hsub
    rw [← Submodule.smul_mem_iff _ hn,he]
    exact Submodule.sub_mem _ hstable (Submodule.smul_mem _ _ hz)

/-- A maximal subspace avoiding x supplies a kernel for the functional. -/
private theorem separating (x : Space) (p : Submodule ℝ Space) (hx : x ∉ p) :
    ∃ L : Space →ₗ[ℝ] ℝ, L x = 1 ∧ ∀ y ∈ p, L y = 0 := by
  let E := {s : Submodule ℝ Space | x ∉ s}
  have upper (c : Set (Submodule ℝ Space)) (hc : c ⊆ E)
      (chain : IsChain (· ≤ ·) c) (u : Submodule ℝ Space) (hu : u ∈ c) :
      ∃ ub ∈ E, ∀ z ∈ c, z ≤ ub := by
    have : Nonempty c := ⟨⟨u,hu⟩⟩
    refine ⟨⨆ i : c, i.val,?_,fun z hz => le_iSup Subtype.val (⟨z,hz⟩ : c)⟩
    intro h
    obtain ⟨i,hi⟩ := (Submodule.mem_iSup_of_directed Subtype.val
      (directedOn_iff_directed.mp chain.directedOn)).mp h
    exact hc i.property hi
  obtain ⟨s,hs,hmax⟩ := zorn_le_nonempty₀ E upper p hx
  have nx : x ∉ s := hmax.1
  have rep (y : Space) : ∃ a : ℝ, y - a • x ∈ s := by
    by_cases hy : y ∈ s
    · exact ⟨0,by simpa using hy⟩
    have h : x ∈ Submodule.span ℝ (insert y (s : Set Space)) := by
      by_contra bad
      have le : s ≤ Submodule.span ℝ (insert y (s : Set Space)) :=
        fun z hz => Submodule.subset_span (Set.mem_insert_of_mem _ hz)
      exact hy (hmax.2 bad le (Submodule.subset_span (Set.mem_insert _ _)))
    rw [Submodule.mem_span_insert,Submodule.span_eq] at h
    obtain ⟨a,z,hz,eq⟩ := h
    have ha : a ≠ 0 := by
      intro e
      rw [e,zero_smul,zero_add] at eq
      exact nx (eq.symm ▸ hz)
    refine ⟨a⁻¹,?_⟩
    rw [eq,smul_add,inv_smul_smul₀ ha,sub_add_cancel_left]
    exact s.neg_mem (s.smul_mem _ hz)
  choose L hL using rep
  have unique (y : Space) (b : ℝ) (hb : y - b • x ∈ s) : L y = b := by
    by_contra h
    have h' := s.sub_mem hb (hL y)
    rw [sub_sub_sub_cancel_left,← sub_smul,s.smul_mem_iff (sub_ne_zero.mpr h)] at h'
    exact nx h'
  let f : Space →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := by
      intro y z
      apply unique
      rw [add_smul,add_sub_add_comm]
      exact s.add_mem (hL y) (hL z)
    map_smul' := by
      intro a y
      apply unique
      rw [RingHom.id_apply,smul_eq_mul,mul_smul,← smul_sub]
      exact s.smul_mem a (hL y)
  }
  exact ⟨f,unique x 1 (by simp),fun y hy => unique y 0 (by simpa using hs hy)⟩

private theorem extracts (i : ℕ) :
    ∃ L : Space →ₗ[ℝ] ℝ, ∀ j : ℕ, L (mono j) = if i = j then 1 else 0 := by
  obtain ⟨L,e,z⟩ := separating _ _ (independent i)
  refine ⟨L,fun j => ?_⟩
  split
  · rename_i h
    exact h ▸ e
  · rename_i h
    exact z _ (Submodule.subset_span ⟨j,h,rfl⟩)

def extract (i : ℕ) : (ℝ → ℝ) →ₗ[ℝ] ℝ := (extracts i).choose

theorem extract_pow (i j : ℕ) :
    extract i (fun q : ℝ => q^j) = if i = j then 1 else 0 :=
  (extracts i).choose_spec j

end
end HeapBounds.Inventory.Lower.ThirtyOne.Score
#print axioms HeapBounds.Inventory.Lower.ThirtyOne.Score.extract_pow
