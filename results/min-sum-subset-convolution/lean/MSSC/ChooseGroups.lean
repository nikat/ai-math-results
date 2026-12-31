import MSSC.ChooseLabels
import MSSC.JoinPrepared

/-! For each structural key the unrestricted coordinates can be
recovered from the first field of a label. This lets the quota
enumerator replace either structural list, up to a permutation. -/
namespace MSSC.Covering.Quota

variable {n : Nat} {ps : List (Part n)} {ts js : List (Index n)}

def Supported (f : Fin n → Bool) (x : Index n) : Prop :=
  ∀ i, bitsOf x i = true → f i = true

private theorem bits_mask (f : Fin n → Bool) (i : Fin n) : bitsOf (mask f) i = f i :=
  mask_bit f i

private theorem choices_iff (f d : Fin n → Bool) (clear : ∀ i, f i = true → d i = false)
    (E : Index n) :
    E ∈ Join.choices f d ↔
      ∃ x, Supported f x ∧ mask (fun i => bitsOf (mask d) i || bitsOf x i) = E := by
  rw [Join.mem_choices]
  constructor
  · intro h
    refine ⟨mask (fun i => f i && bitsOf E i),?_,?_⟩
    · intro i hi
      rw [bits_mask,Bool.and_eq_true] at hi
      exact hi.1
    · apply index_ext
      intro i
      rw [mask_bit,bits_mask,bits_mask]
      cases e : f i with
      | false => simp only [Bool.false_and,Bool.or_false]; exact (h i e).symm
      | true => simp [clear i e,bitsOf]
  · rintro ⟨x,s,rfl⟩ i hi
    have hx : bitsOf x i = false := Bool.eq_false_iff.mpr (fun h => by
      have := s i h
      simp [hi] at this)
    rw [bits_mask,bits_mask,hx,Bool.or_false]

variable (m : MapSpec n) (a : Mask.Addr m.bits) (g : Index n)

def leftFree (i : Fin n) := !m.D a i && !bitsOf g i
def rightFree (i : Fin n) := m.D a i && !bitsOf g i

def leftA := Join.common m a g
def leftB := mask (fun i => if m.D a i then !bitsOf g i else bitsOf g i)
def rightA := Join.outside m a g
def rightB := Join.common m a g

theorem left_clear (sub : ∀ i ∈ coordinates ps, leftFree m a g i = true) :
    Clear true (leftA m a g) (leftB m a g) ps := by
  intro i hi
  have eq := sub i hi
  simp only [leftA,leftB,Join.common,bits_mask]
  unfold leftFree at eq
  cases h : m.D a i <;> cases e : bitsOf g i <;> simp_all

theorem right_clear (sub : ∀ i ∈ coordinates ps, rightFree m a g i = true) :
    Clear false (rightA m a g) (rightB m a g) ps := by
  intro i hi
  have eq := sub i hi
  simp only [rightA,Join.outside,bits_mask]
  unfold rightFree at eq
  cases h : m.D a i <;> cases e : bitsOf g i <;> simp_all

private theorem target_bit (d k b : Bool) (h : b = true → (!d && !k) = true) :
    ((if d then !k else k) || b) = (if d then !k else k || ((d && k) || b)) := by
  revert d k b
  decide

theorem left_target {x : Index n} (s : Supported (leftFree m a g) x) :
    (moveLabel true (leftA m a g) (leftB m a g) x).2 =
      Join.targetOf m a g (moveLabel true (leftA m a g) (leftB m a g) x).1 := by
  apply index_ext
  intro i
  simp only [moveLabel,leftA,leftB,Join.common,Join.targetOf,ite_true,mask_bit,bits_mask]
  exact target_bit _ _ _ (s i)

theorem left_perm (nd : (coordinates ps).Nodup) (ht : ts.Nodup)
    (sub : ∀ i ∈ coordinates ps, leftFree m a g i = true)
    (spec : ∀ x, Realizes ps x ↔ Supported (leftFree m a g) x ∧
      m.valid (moveLabel true (leftA m a g) (leftB m a g) x).1 = true ∧
      (moveLabel true (leftA m a g) (leftB m a g) x).2 ∈ ts) :
    (labels true (leftA m a g) (leftB m a g) ps).Perm (Join.leftGroup m a ts g.val) := by
  have clear := left_clear m a g sub
  have donors (E : Index n) : E ∈ Join.groupDonors m a g ↔
      ∃ x, Supported (leftFree m a g) x ∧
        (moveLabel true (leftA m a g) (leftB m a g) x).1 = E := by
    apply choices_iff (leftFree m a g) (fun i => m.D a i && bitsOf g i) _ E
    intro i
    unfold leftFree
    cases m.D a i <;> cases bitsOf g i <;> decide
  apply Join.perm_of_nodup (labels_nodup nd clear)
    (show (Join.leftGroup m a ts g.val).Nodup from
      List.filter_sublist.nodup (Join.labels m a ht ht).ndLeft)
  rintro ⟨E,T⟩
  rw [mem_labels nd clear,Join.mem_leftGroup,donors]
  constructor
  · rintro ⟨x,hx,eq⟩
    obtain ⟨s,v,t⟩ := (spec x).mp hx
    have target := left_target m a g s
    have fst := congrArg Prod.fst eq
    rw [eq] at v t target
    exact ⟨⟨x,s,fst⟩,target,v,t⟩
  · rintro ⟨⟨x,s,rfl⟩,rfl,v,t⟩
    have target := left_target m a g s
    exact ⟨x,(spec x).mpr ⟨s,v,by rw [target]; exact t⟩,Prod.ext rfl target⟩

theorem right_perm (nd : (coordinates ps).Nodup) (hj : js.Nodup)
    (sub : ∀ i ∈ coordinates ps, rightFree m a g i = true)
    (spec : ∀ x, Realizes ps x ↔ Supported (rightFree m a g) x ∧
      ¬m.fixed (moveLabel false (rightA m a g) (rightB m a g) x).1 a ∧
      (moveLabel false (rightA m a g) (rightB m a g) x).1 ∈ js) :
    (labels false (rightA m a g) (rightB m a g) ps).Perm (Join.rightGroup m a js g.val) := by
  have clear := right_clear m a g sub
  have seconds (J : Index n) : J ∈ Join.groupSeconds m a g ↔
      ∃ x, Supported (rightFree m a g) x ∧
        (moveLabel false (rightA m a g) (rightB m a g) x).1 = J := by
    apply choices_iff (rightFree m a g) (fun i => !m.D a i && bitsOf g i) _ J
    intro i
    unfold rightFree
    cases m.D a i <;> cases bitsOf g i <;> decide
  apply Join.perm_of_nodup (labels_nodup nd clear)
    (show (Join.rightGroup m a js g.val).Nodup from
      List.filter_sublist.nodup (Join.labels m a hj hj).ndRight)
  rintro ⟨J,K⟩
  rw [mem_labels nd clear,Join.mem_rightGroup,seconds]
  constructor
  · rintro ⟨x,hx,eq⟩
    obtain ⟨s,v,t⟩ := (spec x).mp hx
    rw [eq] at v t
    exact ⟨⟨x,s,congrArg Prod.fst eq⟩,(congrArg Prod.snd eq).symm,v,t⟩
  · rintro ⟨⟨x,s,rfl⟩,rfl,v,t⟩
    exact ⟨x,(spec x).mpr ⟨s,v,t⟩,rfl⟩

end MSSC.Covering.Quota
