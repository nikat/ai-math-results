import MSSC.ChooseLayers

/-! On an exact layer covering all free right coordinates, fixedness
cannot vary within a key. If D misses the key, a fixed mask must equal
the union of D and the key. Matching that union's counts forces every
candidate to contain all of D. -/
namespace MSSC.Covering.Quota

variable {n : Nat} {ps : List (Part n)} {x J U : Index n}

/-- Inclusion and equal slice counts give equality on covered positions. -/
theorem Layer.bit_of_subset (low : Layer ps J) (high : Layer ps U)
    (sub : ∀ i, bitsOf J i = true → bitsOf U i = true)
    (i : Fin n) (hi : i ∈ coordinates ps) (present : bitsOf U i = true) :
    bitsOf J i = true := by
  obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hi
  have same : (fun j => bitsOf J j && bitsOf U j) = bitsOf J := by
    funext j
    cases e : bitsOf J j with
    | false => rfl
    | true => simp [sub j e]
  have incl : (p.positions.filter (bitsOf J)).Sublist (p.positions.filter (bitsOf U)) := by
    have h := List.filter_sublist (l:=p.positions.filter (bitsOf U)) (p:=bitsOf J)
    rw [List.filter_filter,same] at h
    exact h
  have eq := incl.eq_of_length (by
    rw [← List.countP_eq_length_filter,← List.countP_eq_length_filter,low p hp,high p hp])
  have h : i ∈ p.positions.filter (bitsOf J) := eq.symm ▸ List.mem_filter.mpr ⟨mem,present⟩
  exact (List.mem_filter.mp h).2

variable (m : MapSpec n) (a : Mask.Addr m.bits) (g : Index n)

def rightTop := mask (fun i => m.D a i || bitsOf g i)

/-- Reject exactly when D misses the key and the maximal right mask
passes every quota. The test uses no enumeration of candidate labels. -/
def rightEnabled (ps : List (Part n)) : Bool :=
  !(decide (∀ i, m.D a i = true → bitsOf g i = false) &&
    ps.all (fun p => decide (p.positions.countP (bitsOf (rightTop m a g)) = p.quota)))

theorem rightDisabled_iff (ps : List (Part n)) :
    rightEnabled m a g ps = false ↔
      (∀ i, m.D a i = true → bitsOf g i = false) ∧ Layer ps (rightTop m a g) := by
  simp [rightEnabled,Layer,List.all_eq_true]

theorem rightEnabled_of_overlap (ps : List (Part n)) (i : Fin n)
    (hd : m.D a i = true) (hg : bitsOf g i = true) : rightEnabled m a g ps = true := by
  rw [← Bool.not_eq_false]
  intro bad
  exact Bool.false_ne_true (((rightDisabled_iff m a g ps).mp bad).1 i hd |>.symm.trans hg)

theorem rightEnabled_of_mismatch (p : Part n) (hp : p ∈ ps)
    (ne : p.positions.countP (bitsOf (rightTop m a g)) ≠ p.quota) :
    rightEnabled m a g ps = true := by
  rw [← Bool.not_eq_false]
  intro bad
  exact ne (((rightDisabled_iff m a g ps).mp bad).2 p hp)

private theorem fixed_bit (d k b : Bool) (sub : b = true → (d && !k) = true)
    (fix : ((!d && k) || b) = false → d = false) :
    (d = true → k = false) ∧ ((!d && k) || b) = (d || k) := by
  revert d k b
  decide

private theorem jump_bit (d k b : Bool) (sub : b = true → (d && !k) = true) :
    ((!d && k) || b) = true → (d || k) = true := by
  revert d k b
  decide

abbrev rightMask (x : Index n) :=
  (moveLabel false (rightA m a g) (rightB m a g) x).1

theorem rightMask_bit (x : Index n) (i : Fin n) :
    bitsOf (rightMask m a g x) i = ((!m.D a i && bitsOf g i) || bitsOf x i) := by
  unfold rightMask moveLabel rightA Join.outside bitsOf
  simp only [mask_bit]

theorem right_fixed_iff (cover : ∀ i, rightFree m a g i = true → i ∈ coordinates ps)
    (sub : Supported (rightFree m a g) x) (layer : Layer ps (rightMask m a g x)) :
    m.fixed (rightMask m a g x) a ↔ rightEnabled m a g ps = false := by
  rw [rightDisabled_iff]
  constructor
  · intro fix
    have facts (i : Fin n) := fixed_bit (m.D a i) (bitsOf g i) (bitsOf x i) (sub i)
      (by rw [← rightMask_bit]; exact fix i)
    have eq : rightMask m a g x = rightTop m a g := by
      apply index_ext
      intro i
      change bitsOf (rightMask m a g x) i = (mask _).val.testBit i.val
      rw [rightMask_bit,mask_bit]
      exact (facts i).2
    exact ⟨fun i => (facts i).1,eq ▸ layer⟩
  · rintro ⟨disjoint,top⟩ i hi
    have incl (j : Fin n) : bitsOf (rightMask m a g x) j = true →
        bitsOf (rightTop m a g) j = true := by
      rw [rightMask_bit]
      change _ → (mask _).val.testBit j.val = true
      rw [mask_bit]
      exact jump_bit _ _ _ (sub j)
    cases hd : m.D a i with
    | false => rfl
    | true =>
      have free : rightFree m a g i = true := by simp [rightFree,hd,disjoint i hd]
      have h := layer.bit_of_subset top incl i (cover i free)
        (by simp [rightTop,bitsOf,mask_bit,hd])
      exact h.symm.trans hi

theorem right_uniform {js : List (Index n)}
    (cover : ∀ i, rightFree m a g i = true → i ∈ coordinates ps)
    (layer : ∀ J, J ∈ js ↔ Layer ps J) (x : Index n)
    (sub : Supported (rightFree m a g) x) (mem : rightMask m a g x ∈ js) :
    ¬m.fixed (rightMask m a g x) a ↔ rightEnabled m a g ps = true := by
  rw [right_fixed_iff m a g cover sub ((layer _).mp mem),Bool.not_eq_false]

end MSSC.Covering.Quota
