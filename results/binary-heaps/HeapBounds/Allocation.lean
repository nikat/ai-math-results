import HeapBounds.Census

/-!
# Localizing the fifteen-key resampling condition

For a fixed parent position, expose the ordered pair of original seven-key
blocks assigned to it by the stable schedule. Altering the ranks on this
site while preserving its two type indices leaves both the assignment and
the observations at every other selected position unchanged.
-/

namespace HeapBounds.Inventory.Lower.Fifteen.Allocation
open HeapBounds.Seven Finset
noncomputable section

variable {k : ℕ}

/-- The information that must be preserved when the free key at i and
the two source blocks a,b are resampled in the ambient assignment. -/
structure Agree (i a b : Fin (2^k)) (s t : Sample k) : Prop where
  free : ∀ j : Fin (2^k), j.val < 2^k/16 → j ≠ i →
    value s (2^k/16+j.val-1) = value t (2^k/16+j.val-1)
  others : ∀ c : Fin (2^k), c.val < 2^k/8 → c ≠ a → c ≠ b → seven s c = seven t c
  fst : kind (seven s a) = kind (seven t a)
  snd : kind (seven s b) = kind (seven t b)

/-- Read one pair of fixed input blocks, independently of the selection
rule. Its free key is at the array position of parent i. -/
def localRead (i a b : Fin (2^k)) (f : Test) (s : Sample k) : ℝ :=
  f (marks (seven s a)) (marks (seven s b))
    (observe (value s (2^k/16+i.val-1)) (seven s a) (seven s b))

/-- Conditional mean identity for one fixed site. Its multiplier can
depend on the exterior and the two retained types. -/
def SingleSite : Prop :=
  ∀ (k : ℕ) (i a b : Fin (2^k)), i.val < 2^k/16 → a.val < 2^k/8 → b.val < 2^k/8 → a ≠ b →
    ∀ (f : Test) (W : Sample k → ℝ), (∀ s t, Agree i a b s t → W s = W t) →
      (∑ s, localRead i a b f s * W s) = ∑ s, localRead i a b (resample f) s * W s

variable {i j a b : Fin (2^k)} {s t : Sample k}

namespace Agree

/-- All routing decisions use only seven-key type indices. -/
theorem kinds (h : Agree i a b s t) (c : Fin (2^k)) :
    kind (seven s c) = kind (seven t c) := by
  by_cases ca : c = a
  · exact ca.symm ▸ h.fst
  by_cases cb : c = b
  · exact cb.symm ▸ h.snd
  by_cases active : c.val < 2^k/8
  · rw [h.others c active ca cb]
  · simp [seven,active]

theorem buckets (h : Agree i a b s t) (d : ℕ) : bucket s d = bucket t d := by
  simp only [bucket,h.kinds]

theorem counts (h : Agree i a b s t) (d : ℕ) : raw7 d k s = raw7 d k t := by
  rw [← bucket_length,← bucket_length,h.buckets]

theorem quota_eq (h : Agree i a b s t) : take03 k s = take03 k t := by
  simp only [take03,h.counts,cap03]

theorem remainders (h : Agree i a b s t) (d : ℕ) :
    remainder d k s = remainder d k t := by
  simp only [remainder,h.counts,h.quota_eq]

theorem starts (h : Agree i a b s t) (d : ℕ) : start d k s = start d k t := by
  simp only [start,h.quota_eq,h.remainders]

theorem aligned_eq (h : Agree i a b s t) (d : ℕ) : same d k s = same d k t := by
  simp only [same,aligned,h.remainders,h.starts]

theorem held_eq (h : Agree i a b s t) : held k s = held k t := by
  simp only [held,h.aligned_eq,capHeld]

theorem selected_iff (h : Agree i a b s t) (x : ℕ) :
    selected s x ↔ selected t x := by
  simp only [selected,inside,base,amount,firstPair,skipped,h.quota_eq,h.held_eq,
    h.aligned_eq,h.starts]

theorem addresses (h : Agree i a b s t) (x : ℕ) : address s x = address t x := by
  have r : run s x = run t x := by simp only [run,h.starts]
  have u (d : ℕ) : offset s d = offset t d := by simp only [offset,h.quota_eq]
  simp only [address,r,u,h.quota_eq,h.starts]

theorem sources (h : Agree i a b s t) (x : ℕ) : source s x = source t x := by
  let getAt (xs : List (Fin (2^k))) (r : ℕ) : Fin (2^k) :=
    if hr : r < xs.length then xs.get ⟨r,hr⟩ else ⟨0,Nat.two_pow_pos k⟩
  change getAt (bucket s (address s x).1) (address s x).2 =
    getAt (bucket t (address t x).1) (address t x).2
  rw [h.addresses,h.buckets]

end Agree

/-- The event of selecting this pair of original indices at this slot. -/
abbrev Assigned (i a b : Fin (2^k)) (s : Sample k) : Prop :=
  selected s i.val ∧ source s (2*i.val) = a ∧ source s (2*i.val+1) = b

theorem Agree.assigned_iff (h : Agree i a b s t) :
    Assigned i a b s ↔ Assigned i a b t := by
  simp only [Assigned,h.selected_iff,h.sources]

theorem selected_lt {x : ℕ} (h : selected s x) : x < 2^k/16 := by
  rcases h with hi|⟨d,hd,hx⟩
  · exact hi.trans_le (take_bound s)
  · exact (inside_bounds s (mem_range.mp hd) hx).2

theorem assigned_valid (h : Assigned i a b s) :
    i.val < 2^k/16 ∧ a.val < 2^k/8 ∧ b.val < 2^k/8 ∧ a ≠ b := by
  obtain ⟨sel,rfl,rfl⟩ := h
  have hi := selected_lt sel
  have hx : 2*i.val < 2^k/8 := by omega
  have hy : 2*i.val+1 < 2^k/8 := by omega
  refine ⟨hi,(source_spec s _ hx).1,(source_spec s _ hy).1,?_⟩
  intro e
  have eq := source_injective s hx hy e
  omega

/-- Both sources at another position are outside the resampled pair.
This also handles consecutive positions on either side of a boundary. -/
theorem Agree.other_block (h : Agree i a b s t) (p : Assigned i a b s)
    (ne : j ≠ i) (hj : selected s j.val) {x : ℕ}
    (hx : x = 2*j.val ∨ x = 2*j.val+1) :
    seven s (source s x) = seven t (source t x) := by
  have hi := selected_lt p.1
  have hj' := selected_lt hj
  have hne : j.val ≠ i.val := fun eq => ne (Fin.ext eq)
  have xx : x < 2^k/8 := by omega
  rw [← h.sources]
  apply h.others _ (source_spec s _ xx).1
  · intro e
    have eq := source_injective s xx (by omega : 2*i.val < 2^k/8) (e.trans p.2.1.symm)
    omega
  · intro e
    have eq := source_injective s xx (by omega : 2*i.val+1 < 2^k/8) (e.trans p.2.2.symm)
    omega

theorem Agree.other_read (h : Agree i a b s t) (p : Assigned i a b s)
    (ne : j ≠ i) (g : Test) : read rows g k j s = read rows g k j t := by
  by_cases active : selected s j.val
  · have active' := (h.selected_iff _).mp active
    have left := h.other_block p ne active (Or.inl rfl)
    have right := h.other_block p ne active (Or.inr rfl)
    have free := h.free j (selected_lt active) ne
    simp only [read,rows,ite_eq_left active,ite_eq_left active',row,left,right,free]
  · have inactive := mt (h.selected_iff _).mpr active
    simp only [read,rows,ite_eq_right active,ite_eq_right inactive]

/-- An exterior multiplier, supported on one part of the partition. -/
def weight (i j a b : Fin (2^k)) (g : Test) (s : Sample k) : ℝ :=
  if Assigned i a b s then read rows g k j s else 0

theorem weight_agree (ne : j ≠ i) (g : Test) (h : Agree i a b s t) :
    weight i j a b g s = weight i j a b g t := by
  by_cases p : Assigned i a b s
  · rw [weight,weight,ite_eq_left p,ite_eq_left (h.assigned_iff.mp p)]
    exact h.other_read p ne g
  · simp only [weight,ite_eq_right p,ite_eq_right (mt h.assigned_iff.mpr p)]

theorem decompose (i j : Fin (2^k)) (f g : Test) (s : Sample k) :
    read rows f k i s * read rows g k j s =
      ∑ a, ∑ b, localRead i a b f s * weight i j a b g s := by
  by_cases p : selected s i.val
  · let x := source s (2*i.val)
    let y := source s (2*i.val+1)
    rw [sum_eq_single_of_mem x (mem_univ _)]
    · rw [sum_eq_single_of_mem y (mem_univ _)]
      · have h : Assigned i x y s := ⟨p,rfl,rfl⟩
        rw [weight,ite_eq_left h]
        congr 1
        simp only [read,rows,ite_eq_left p,localRead,x,y,row]
      · intro c _ ne
        have h : ¬Assigned i x c s := fun hc => ne hc.2.2.symm
        simp only [weight,ite_eq_right h,mul_zero]
    · intro c _ ne
      apply sum_eq_zero
      intro d _
      have h : ¬Assigned i c d s := fun hc => ne hc.2.1.symm
      simp only [weight,ite_eq_right h,mul_zero]
  · have z (a b : Fin (2^k)) : weight i j a b g s = 0 := ite_eq_right (fun h => p h.1)
    simp only [z,mul_zero,sum_const_zero,read,rows,ite_eq_right p,zero_mul]

theorem sum_decompose (i j : Fin (2^k)) (f g : Test) :
    (∑ s, read rows f k i s * read rows g k j s) =
      ∑ a, ∑ b, ∑ s, localRead i a b f s * weight i j a b g s := by
  simp only [decompose]
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

/-- A fixed pair of sources contributes the correct cross moment. A pair
that cannot be assigned contributes zero on both sides. -/
theorem fixed_pair (site : SingleSite) (ne : j ≠ i) (a b : Fin (2^k)) (f g : Test) :
    (∑ s, localRead i a b f s * weight i j a b g s) =
      ∑ s, localRead i a b (resample f) s * weight i j a b g s := by
  by_cases p : ∃ s, Assigned i a b s
  · obtain ⟨s,h⟩ := p
    obtain ⟨hi,ha,hb,ab⟩ := assigned_valid h
    exact site k i a b hi ha hb ab f _ (fun _ _ hst => weight_agree ne g hst)
  · have z (s : Sample k) : weight i j a b g s = 0 :=
      ite_eq_right (fun h => p ⟨s,h⟩)
    simp only [z,mul_zero]

/-- Conditioning on the ordered pair of original sources reduces
adaptive resampling to the one-site identity. -/
theorem fresh_of_singleSite (site : SingleSite) : Fresh rows := by
  constructor
  · intro k i j ne f g
    rw [sum_decompose,sum_decompose]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => fixed_pair site ne.symm a b f g
  intro k i f
  let one : Test := fun _ _ _ => 1
  have e (F : Test) (σ : Sample k) :
      read rows F k i σ * read rows one k i σ = read rows F k i σ := by
    unfold read
    cases rows k i σ <;> simp [one]
  have id (F : Test) : (∑ s, read rows F k i s) =
      ∑ a, ∑ b, ∑ s, localRead i a b F s * weight i i a b one s := by
    simpa only [e] using sum_decompose i i F one
  rw [id f,id (resample f)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases p : ∃ s, Assigned i a b s
  · obtain ⟨s,h⟩ := p
    obtain ⟨hi,ha,hb,ab⟩ := assigned_valid h
    apply site k i a b hi ha hb ab f
    intro σ τ eq
    have w (x : Sample k) :
        weight i i a b one x = if Assigned i a b x then 1 else 0 := by
      by_cases q : Assigned i a b x
      · simp [weight,q,read,rows,one]
      · simp [weight,q]
    rw [w,w]
    by_cases t : Assigned i a b σ
    · rw [ite_eq_left t,ite_eq_left (eq.assigned_iff.mp t)]
    · rw [ite_eq_right t,ite_eq_right (mt eq.assigned_iff.mpr t)]
  · have z (s : Sample k) : weight i i a b one s = 0 :=
      ite_eq_right (fun h => p ⟨s,h⟩)
    simp only [z,mul_zero]

def readyOfSingleSite (site : SingleSite) : Ready :=
  completeReady (fresh_of_singleSite site)

end
end HeapBounds.Inventory.Lower.Fifteen.Allocation

#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.Agree.assigned_iff
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.Agree.other_read
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.fresh_of_singleSite
#print axioms HeapBounds.Inventory.Lower.Fifteen.Allocation.readyOfSingleSite
