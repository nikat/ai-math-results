import HeapBounds.Repack

/-! Place copies of an arbitrary comparison program on disjoint consecutive
intervals of one larger input. Only the marginal law of each copy matters.
The final joins are charged for every input separately. -/

namespace HeapBounds.Repack
open HeapBounds.Tree Finset

theorem all_labels {s : Tree} {n : ℕ} (fs : Fits n s) (len : s.keys.length = n) :
    s.keys.Perm (List.range n) := by
  have sub : s.keys.toFinset ⊆ (List.range n).toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (List.mem_range.mpr (fs.2 i (List.mem_toFinset.mp hi)))
  have eq := eq_of_subset_of_card_le sub (by
    rw [List.toFinset_card_of_nodup fs.1,List.toFinset_card_of_nodup List.nodup_range,
        List.length_range,len])
  refine (List.perm_ext_iff_of_nodup fs.1 List.nodup_range).mpr ?_
  intro i
  rw [← List.mem_toFinset,eq,List.mem_toFinset]

def segment (a n : ℕ) := (List.range n).map fun i => a+i

theorem interval_copy {s : Tree} {p : Prog} {n a N : ℕ}
    (fs : Fits n s) (len : s.keys.length = n) (gp : Good n s p)
    (bound : a+n ≤ N) :
    ∃ q, mean N q = mean n p ∧ ∀ σ : Ranks N,
      let t := q.run (value σ)
      t.shape = s.shape ∧ lab t = ↑(segment a n) ∧ t.Heap (value σ) ∧
      q.Uses (value σ) (List.range N) := by
  let e : Fin n ↪ Fin N := {
    toFun := fun i => ⟨a+i.val,by omega⟩
    inj' := by
      intro i j he
      exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val he))
  }
  let t := s.relabel (labelMap e)
  have b : t.keys.Perm (segment a n) := by
    unfold t segment
    rw [Tree.relabel_keys]
    refine ((all_labels fs len).map _).trans ?_
    have em : (List.range n).map (labelMap e) = (List.range n).map (fun i => a+i) :=
      List.map_congr_left fun i hi => labelMap_apply e (List.mem_range.mp hi)
    rw [em]
  have inc : t.keys ⊆ List.range N := by
    apply b.subset.trans
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := List.mem_range.mp hj
    exact List.mem_range.mpr (by omega)
  obtain ⟨g,m⟩ := relabel_good fs (Tree.relabel_shape s (labelMap e)).symm gp e
    (by rw [Tree.relabel_keys])
  refine ⟨_,m,fun σ => ?_⟩
  obtain ⟨shape,perm,heap,used⟩ := g σ
  exact ⟨shape.trans (Tree.relabel_shape s _),
    Multiset.coe_eq_coe.mpr (perm.trans b),heap,Prog.uses_mono _ _ _ _ used inc⟩

noncomputable def avg {N : ℕ} (z : Ranks N → ℕ) : ℝ :=
  (∑ σ, (z σ : ℝ)) / Fintype.card (Ranks N)

theorem avg_add {N : ℕ} (z : Ranks N → ℕ) (q : Prog) :
    avg (fun σ => z σ + q.cost (value σ)) = avg z + mean N q := by
  simp [avg,mean,sum_add_distrib,add_div]

theorem segment_append (a n : ℕ) :
    (List.range a : Multiset ℕ) + ↑(segment a n) = ↑(List.range (a+n)) := by
  rw [Multiset.coe_add,List.range_add]; rfl

/-- The total cost of the copies is a fixed random variable z that does
not depend on the auxiliary forest, the free labels or any previous path. -/
theorem copies {n B : ℕ} {s : Tree} {p : Prog} (cut : ∀ t : Tree, t.shape = s.shape → t.keys.length = n → Cut t B)
    (fs : Fits n s) (len : s.keys.length = n) (gp : Good n s p)
    (N k m : ℕ) (mn : m*n ≤ N) :
    ∃ z : Ranks N → ℕ, avg z = m * mean n p ∧
      ∀ (f : Multiset Tree) (l : Multiset ℕ), width f + m*(n+1) = 2^k →
      l.card + 1 = f.card + m →
      labels f + l + ↑(List.range (m*n)) = (List.range N : Multiset ℕ) →
      ∃ P : Prog, ∀ σ : Ranks N, Ready f (value σ) →
        Delivers k (List.range N) P (value σ) (z σ + m*B + allowance f) := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0,by simp [avg],?_⟩
    intro f l w a e
    simp only [zero_mul,add_zero,List.range_zero,Multiset.coe_nil] at w a e
    obtain ⟨P,hP⟩ := regroup k (List.range N) f l w a
    exact ⟨P, fun σ hf => by simpa using hP _ hf e⟩
  | succ m ih =>
    rw [Nat.succ_mul] at mn
    obtain ⟨z,ez,hz⟩ := ih (by omega)
    obtain ⟨q,em,hq⟩ := interval_copy fs len gp mn
    refine ⟨fun σ => z σ + q.cost (value σ),?_,?_⟩
    · rw [avg_add,em,ez,Nat.cast_succ,add_mul,one_mul]
    intro f l w a e
    rw [Nat.succ_mul] at w e
    have nextStep (t : Tree) : ∃ P : Prog, t.shape = s.shape → lab t = ↑(segment (m*n) n) →
        ∀ σ : Ranks N, Ready f (value σ) → t.Heap (value σ) →
          Delivers k (List.range N) P (value σ) (z σ + (m+1)*B + allowance f) := by
      by_cases valid : t.shape = s.shape ∧ lab t = ↑(segment (m*n) n)
      · have nt : t.keys.length = n := by
          have := congrArg Multiset.card valid.2
          simpa [lab,segment] using this
        obtain ⟨g,r,wg,bg,ar,er,hg⟩ := cut t valid.1 nt
        have w' : width (f+g) + m*(n+1) = 2^k := by rw [width_add]; omega
        have a' : (l+r).card + 1 = (f+g).card + m := by
          rw [Multiset.card_add,Multiset.card_add]
          omega
        have e' : labels (f+g) + (l+r) + ↑(List.range (m*n)) = (List.range N : Multiset ℕ) := by
          rw [labels_add,← e,← segment_append,← valid.2,← er]
          ac_rfl
        obtain ⟨P,hP⟩ := hz (f+g) (l+r) w' a' e'
        refine ⟨P,fun _ _ σ hf ht => ?_⟩
        obtain ⟨hp,hh,hk,hu,hc⟩ := hP σ (hf.add (hg _ ht))
        refine ⟨hp,hh,hk,hu,?_⟩
        rw [allowance_add] at hc
        rw [Nat.succ_mul]
        omega
      · exact ⟨.pure nil, fun a b => (valid ⟨a,b⟩).elim⟩
    choose next spec using nextStep
    refine ⟨q.bind next,fun σ hf => ?_⟩
    obtain ⟨ct,et,ht,used⟩ := hq σ
    obtain ⟨hp,hh,hk,hu,hc⟩ := spec _ ct et σ hf ht
    unfold Delivers
    simp only [Prog.run_bind,Prog.cost_bind]
    exact ⟨hp,hh,hk,Prog.uses_bind _ _ _ _ used hu,by omega⟩

/-- A common final step for both ways of cutting a list of heaps. -/
theorem finishRepeated (n k m r B : ℕ) (e : m*(n+1)+r = 2^k)
    (z : Ranks (2^k-1) → ℕ)
    (hP : ∀ (f : Multiset Tree) (l : Multiset ℕ), width f + m*(n+1) = 2^k →
      l.card + 1 = f.card + m →
      labels f + l + ↑(List.range (m*n)) = (List.range (2^k-1) : Multiset ℕ) →
      ∃ P : Prog, ∀ σ : Ranks (2^k-1), Ready f (value σ) →
        Delivers k (List.range (2^k-1)) P (value σ) (z σ + B + allowance f)) :
    optCost (2^k-1) + 2*((k:ℝ)+1) ≤ avg z + (B + 2*r) := by
  let N := 2^k-1
  have np : N+1 = 2^k := Nat.sub_add_cancel (Nat.two_pow_pos k)
  rw [Nat.mul_add,Nat.mul_one] at e
  have mn : m*n ≤ N := by
    by_cases mz : m = 0
    · simp [mz]
    · omega
  let f := Multiset.replicate r nil
  let l : Multiset ℕ := segment (m*n) (N-m*n)
  have w : width f + m*(n+1) = 2^k := by
    simp [f,width,ht,Multiset.sum_replicate,Nat.mul_add]
    omega
  have a : l.card + 1 = f.card + m := by
    simp only [f,l,segment,Multiset.coe_card,List.length_map,List.length_range,
      Multiset.card_replicate]
    omega
  have labf : labels f = 0 := by simp [labels,lab,f,keys,Multiset.sum_replicate]
  have el : labels f + l + ↑(List.range (m*n)) = (List.range N : Multiset ℕ) := by
    rw [labf,zero_add,add_comm]
    unfold l
    rw [segment_append,Nat.add_sub_of_le mn]
  obtain ⟨P,hP⟩ := hP f l w a el
  have ready (v : ℕ → ℕ) : Ready f v := by
    intro t ht
    have ht' := (Multiset.mem_replicate.mp ht).2
    subst t
    exact ⟨.zero,trivial⟩
  have deliver (σ : Ranks N) := hP σ (ready _)
  obtain ⟨t,pt,ft,lt⟩ := perfect_exists k
  have pc : ∀ {j : ℕ} {u : Tree}, Perfect j u → Complete j u := by
    intro j u hu
    induction hu with
    | zero => exact .zero
    | step _ b x _ => exact .left x b
  have g : Good N t P := by
    intro σ
    obtain ⟨u,hp,hk,hu,_⟩ := deliver σ
    have perm := all_labels ft lt
    exact ⟨u.same_shape pt,hk.trans perm.symm,hp,
      Prog.uses_mono _ _ _ _ hu perm.symm.subset⟩
  have low : optCost N ≤ mean N P := optCost_le ⟨k,t,pc pt,ft,lt,g⟩
  have af : allowance f = 2*r := by
    simp [allowance,f,ht,fee,Multiset.sum_replicate,mul_comm]
  have charge (σ : Ranks N) :
      (P.cost (value σ) : ℝ) + 2*((k:ℝ)+1) ≤ z σ + (B + 2*r) := by
    have hp := (deliver σ).2.2.2.2
    rw [af,add_assoc (z σ)] at hp
    unfold fee at hp
    exact_mod_cast hp
  have card : (0:ℝ) < Fintype.card (Ranks N) := by exact_mod_cast Fintype.card_pos
  apply (add_le_add_left low _).trans
  unfold mean avg
  have bound := sum_le_sum (s:=univ) (fun σ _ => charge σ)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at bound
  dsimp only [N] at bound card ⊢
  field_simp
  linarith only [bound]

/-- The only error from a nonintegral number of copies is two comparisons
per unused unit of width, irrespective of the large target height k. -/
theorem finite_repetition {n B : ℕ} {s : Tree} {p : Prog} (cut : ∀ t : Tree, t.shape = s.shape → t.keys.length = n → Cut t B)
    (fs : Fits n s) (len : s.keys.length = n) (gp : Good n s p)
    (k m r : ℕ) (e : m*(n+1)+r = 2^k) :
    optCost (2^k-1) + 2*((k:ℝ)+1) ≤ m * (mean n p + B) + 2*r := by
  let N := 2^k-1
  have np : N+1 = 2^k := Nat.sub_add_cancel (Nat.two_pow_pos k)
  rw [Nat.mul_add,Nat.mul_one] at e
  have mn : m*n ≤ N := by
    by_cases mz : m = 0
    · simp [mz]
    · omega
  obtain ⟨z,hz,hP⟩ := copies cut fs len gp N k m mn
  have t := finishRepeated n k m r (m*B)
    (by rw [Nat.mul_add,Nat.mul_one]; exact e) z hP
  rw [hz,Nat.cast_mul] at t
  rw [mul_add (m:ℝ),add_assoc ((m:ℝ)*_)]
  exact t

end HeapBounds.Repack
