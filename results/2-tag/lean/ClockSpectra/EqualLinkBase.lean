import ClockSpectra.EqualAffine
import ClockSpectra.EqualSplit
import ClockSpectra.Reorder

/-! Converting equal split rows to the affine layout. -/
namespace ClockSpectra.EqualLink
open EqualAffine
variable {P : Rules}

theorem all_zero (w : W) (ha : arity w=0) : w=List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hl : arity (i::w)=arity [i]+arity w := arity_cat [i] w
    have h : i=0 := by
      match i with
      | 0 => rfl
      | 1 | 2 => simp [arity] at hl ha
    subst i
    rw [List.length_cons,List.replicate_succ,←ih (by omega)]

theorem to_pieces (w : W) (c : Bool) (ha : arity w=1) (hm : letter c ∈ w) :
    w=pieces (letter c) (w.idxOf (letter c)) (w.length-w.idxOf (letter c)-1) := by
  have hn : (0:Fin 3) ≠ letter c := by cases c <;> decide
  have hx : arity [letter c]=1 := by cases c <;> rfl
  induction w with
  | nil => contradiction
  | cons i w ih =>
    have hl : arity (i::w)=arity [i]+arity w := arity_cat [i] w
    by_cases h : i=letter c
    · subst i
      rw [List.idxOf_cons_self,List.length_cons,pieces]
      simp
      exact all_zero w (by omega)
    · have hm' := (List.mem_cons.mp hm).resolve_left (Ne.symm h)
      have hp : 0 < arity w := by
        have := List.count_pos_iff.mpr hm'
        unfold arity
        cases c
        · change 0<w.count 1 at this;omega
        · change 0<w.count 2 at this;omega
      have hi : i=0 := by
        match i with
        | 0 => rfl
        | 1 | 2 => simp [arity] at hl ha hp;omega
      subst i
      have he := ih (by omega) hm'
      simp only [List.idxOf_cons,beq_iff_eq,hn,ite_false]
      rw [List.length_cons,Nat.add_sub_add_right,
        pieces,List.replicate_succ,List.cons_append,List.cons_append]
      exact congrArg (List.cons 0) he

theorem affineRows (hc : P 0=[0])
    (ho : ∀ r c, (row P r).count (letter c)=1)
    (hs : ∀ r, arity (stripe false (row P r))=1) :
    checkRows P=true := by
  have hw (r c : Bool) : (stripe false (row P r)).count (letter c)+
      (stripe true (row P r)).count (letter c)=1 :=
    (Binary.count_stripe _ _).trans (ho r c)
  have he (r c : Bool) : bit P r c=true ↔ 0<(stripe false (row P r)).count (letter c) := by
    rw [bit,decide_eq_true_eq,List.count_pos_iff]
  have flip (r : Bool) : bit P r true=(!bit P r false) := by
    have hu := hs r
    change (stripe false (row P r)).count (letter false)+
      (stripe false (row P r)).count (letter true)=1 at hu
    have h₁ := he r true
    have h₂ := he r false
    cases h₃ : bit P r true <;> cases h₄ : bit P r false <;>
      simp only [h₃,h₄,Bool.false_eq_true,false_iff,eq_self,true_iff] at h₁ h₂ <;>
        first | rfl | omega
  have shape (r c) : part P r c=pieces (letter c) (left P r c) (right P r c) := by
    apply to_pieces
    · unfold part
      cases hb : bit P r c
      · have h₁ := hw r false
        have h₂ := hw r true
        have h₃ := hs r
        unfold arity at h₃ ⊢
        simp only [Bool.not_false]
        change (stripe false (row P r)).count 1+(stripe true (row P r)).count 1=1 at h₁
        change (stripe false (row P r)).count 2+(stripe true (row P r)).count 2=1 at h₂
        omega
      · exact hs r
    · rw [←List.count_pos_iff]
      have ha := hw r c
      have hb := he r c
      unfold part
      cases hz : bit P r c <;> rw [hz] at hb
      · rw [Bool.not_false];simp only [Bool.false_eq_true,false_iff] at hb;omega
      · exact hb.mp rfl
  apply decide_eq_true
  refine ⟨hc,flip,shape,?_⟩
  intro r c
  have ha := congrArg List.length (shape r c)
  simp only [part,pieces,List.length_append,List.length_replicate,List.length_singleton] at ha
  have h₁ := stripe_lengths (row P r)
  unfold pos offset
  cases hx : bit P r c <;> cases hy : parity (row P r) <;>
    simp [hx] at ha <;> simp [parity] at hy <;> simp <;> omega

end ClockSpectra.EqualLink
