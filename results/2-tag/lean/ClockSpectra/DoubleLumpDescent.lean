import ClockSpectra.DoubleLumpCore

/-! Physical double blocks. The quantity D is the physical distance
between their two starts. An odd distance splits the next row. -/
namespace ClockSpectra.DoubleLump
open Profile
variable {P : Rules} {f : Frame} {a : Vec}

theorem core_child (h : Valid P f) (x i : Bool) (m : Nat) :
    child P x (core (f i) m) =
      child P x (f i) ++ C ((m+(!(x ^^ root P (f i))).toNat)/2) ++
        child P (x ^^ decide ((m+H P f i)%2=1)) (f i) := by
  rw [core,child_add,child_add,child_C h.copy]
  rw [show root P (f i++C m) = decide ((m+H P f i)%2=1) by
    simp [root,parity,expand_add,expand_C h.copy,H,Nat.add_comm];rfl]

theorem next_split (h : Valid P f) (lump : ∀ i, Lump P f i (a i))
    (i : Bool) (hd : D P f a i %2=1) : Split P (next f a) i := by
  obtain ⟨z,l,u,v,ha,hb⟩ := (lump (!i)).data
  intro x
  rw [next,core_child h,show decide ((a i+H P f (!i))%2=1)=true from decide_eq_true hd,
      Bool.xor_true]
  by_cases hx : x=z
  · subst x
    rw [ha,hb,pad]
    exact ⟨l,u+(a i+(!(z ^^ root P (f (!i)))).toNat)/2+v,by simp only [pad,List.append_assoc,C_add];rfl⟩
  · have he : x=(!z) := by cases x <;> cases z <;> simp_all
    rw [he,Bool.not_not,ha,hb,pad]
    rw [←List.append_assoc (C v ++ _) _ _,←List.append_assoc (C v ++ _) _ _]
    simp only [C_add]
    exact ⟨_,_,rfl⟩

theorem next_lump (h : Valid P f) (lump : ∀ i, Lump P f i (a i))
    (i : Bool) (hd : D P f a i %2=0) :
    ∃ m, Lump P (next f a) i m ∧
      m + H P (next f a) (!i) = D P f a i/2 + 2*E P f i := by
  obtain ⟨z,l,u,v,ha,hb⟩ := (lump (!i)).data
  let c (x : Bool) := (a i+(!(x ^^ root P (f (!i)))).toNat)/2
  have he (x : Bool) : child P x (next f a i) =
      child P x (f (!i)) ++ C (c x) ++ child P x (f (!i)) := by
    rw [next,core_child h,show decide ((a i+H P f (!i))%2=1)=false from
      decide_eq_false (by change D P f a i%2 ≠ 1; omega),Bool.xor_false]
  refine ⟨u+c z+l,⟨z,l,u,v+c (!z)+v,?_,?_⟩,?_⟩
  · rw [he,ha]
    change pad l (next f a (!i)) u ++ C (c z) ++ pad l (next f a (!i)) u = _
    simp only [pad,core,List.append_assoc,←C_add]
  · rw [he,hb,C_add,C_add]
  · have hs := child_size P (f (!i)) z
    rw [ha,pad,core,Bool.not_not] at hs
    simp only [List.length_append,C_len] at hs
    rw [next_H h.copy,Bool.not_not,E]
    have hp := h.positive i
    unfold c
    have hx : (expand P (f (!i))).length = H P f (!i) := rfl
    rw [hx] at hs
    unfold D at hd ⊢
    cases z <;> cases hz : root P (f (!i)) <;>
      simp [hz] at hs ⊢ <;> omega

end ClockSpectra.DoubleLump
