import ClockSpectra.DoubleLumpScan

/-! Reading the first pair of frames directly from the physical rules. -/
namespace ClockSpectra.DoubleLump
open Profile

def label (i : Bool) : Fin 3 := if i then 1 else 0
def start (P : Rules) (i : Bool) := P (label i)
def firstRun : W → Nat
  | [] => 0
  | x::w => if x=2 then firstRun w+1 else 0
def middle : W → Nat
  | [] => 0
  | x::w => if x=2 then middle w else firstRun w

def gap? (P : Rules) (i : Bool) :=
  let w := start P i
  let j := label (!i)
  if (stripe false w).count j=1 then none
  else if (stripe false w).count j=2 then some (middle (stripe false w))
  else some (middle (stripe true w))

theorem first_run (i : Bool) (m : Nat) (w : W) :
    firstRun (C m++initial i++w)=m := by
  induction m with
  | zero => cases i <;> rfl
  | succ m ih =>
    rw [show C (m+1)=2::C m from List.replicate_succ ..,List.cons_append,List.cons_append,
      firstRun,ite_eq_left rfl,ih]

theorem middle_eq (i : Bool) (l m u : Nat) :
    middle (pad l (core (initial i) m) u) = m := by
  unfold pad core
  induction l with
  | zero =>
    change middle (initial i++C m++initial i++C u)=m
    cases i
    · exact first_run false m (C u)
    · exact first_run true m (C u)
  | succ l ih =>
    rw [show C (l+1)=2::C l from List.replicate_succ ..,List.cons_append,List.cons_append,
        middle,ite_eq_left rfl,ih]

theorem copies_only (i : Bool) (w : W) (h : w.count (label i) = 0)
    (h' : w.count (label (!i))=0) : w=C w.length := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx : x ≠ label i ∧ w.count (label i)=0 := by
      simp only [List.count_cons,beq_iff_eq] at h
      split at h <;> constructor <;> first | assumption | omega
    have hy : x ≠ label (!i) ∧ w.count (label (!i))=0 := by
      simp only [List.count_cons,beq_iff_eq] at h'
      split at h' <;> constructor <;> first | assumption | omega
    have ex : x=2 := (by decide : ∀ i x, x ≠ label i → x ≠ label (!i) → x=2) i x hx.1 hy.1
    subst x
    rw [List.length_cons,show C (w.length+1)=2::C w.length from List.replicate_succ ..,
      ←ih hx.2 hy.2]

theorem single (i : Bool) (w : W) (h : w.count (label i) = 0)
    (h' : w.count (label (!i))=1) : ∃ l u, w=pad l (initial (!i)) u := by
  obtain ⟨l,u,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (show 0<w.count (label (!i)) by omega))
  rw [List.count_append,List.count_cons] at h h'
  simp only [beq_self_eq_true,ite_true] at h'
  refine ⟨l.length,u.length,?_⟩
  rw [pad,←copies_only i l (by omega) (by omega),←copies_only i u (by omega) (by omega)]
  simp [initial,label]

theorem pair (i : Bool) (w : W) (h : w.count (label i)=0)
    (h' : w.count (label (!i))=2) :
    ∃ l m u, w=pad l (core (initial (!i)) m) u := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (show 0<w.count (label (!i)) by omega))
  rw [List.count_append,List.count_cons] at h h'
  simp only [beq_self_eq_true,ite_true] at h'
  by_cases hp : p.count (label (!i))=1
  · obtain ⟨l,m,he⟩ := single i p (by omega) hp
    refine ⟨l,m,q.length,?_⟩
    rw [pad,core,←copies_only i q (by omega) (by omega),he]
    simp [initial,label,pad]
  · obtain ⟨m,u,he⟩ := single i q (by omega) (by omega)
    refine ⟨p.length,m,u,?_⟩
    rw [pad,core,←copies_only i p (by omega) (by omega),he]
    simp [initial,label,pad]

abbrev Shape (P : Rules) : Prop :=
  P 2=[2] ∧ (P 0).count 0=0 ∧ (P 0).count 1=2 ∧
    (P 1).count 0=2 ∧ (P 1).count 1=0

variable {P : Rules}
theorem start_eq (P : Rules) (i : Bool) : expand P (initial i)=start P i := by
  simp [expand,initial,start,label]

theorem Shape.facts (h : Shape P) (i : Bool) :
    (start P i).count (label i)=0 ∧ (start P i).count (label (!i))=2 := by
  obtain ⟨_,ha,hx,hy,hb⟩ := h
  cases i
  · exact ⟨ha,hx⟩
  · exact ⟨hb,hy⟩

theorem Shape.valid (h : Shape P) : Valid P initial := by
  refine ⟨h.1,?_,fun _ => by simp [initial]⟩
  intro i
  have he := List.count_le_length (a:=label (!i)) (l:=start P i)
  rw [(h.facts i).2] at he
  rw [H,start_eq]
  simp [initial];omega

theorem parse (h : Shape P) (i : Bool) :
    match gap? P i with
    | none => Split P initial i
    | some m => Lump P initial i m := by
  obtain ⟨h₁,h₂⟩ := h.facts i
  have hx := Binary.count_stripe (label i) (start P i)
  have hy := Binary.count_stripe (label (!i)) (start P i)
  rw [h₁] at hx
  rw [h₂] at hy
  unfold gap?
  simp only
  by_cases hs : (stripe false (start P i)).count (label (!i))=1
  · rw [ite_eq_left hs]
    intro x
    rw [child,start_eq]
    exact single i _ (by cases x <;> omega) (by cases x <;> omega)
  · rw [ite_eq_right hs]
    by_cases ha : (stripe false (start P i)).count (label (!i))=2
    · rw [ite_eq_left ha]
      obtain ⟨l,m,u,he⟩ := pair i _ (by omega) ha
      rw [he,middle_eq]
      refine ⟨false,l,u,(stripe true (start P i)).length,?_,?_⟩
      · rw [child,start_eq,he]
      · rw [child,start_eq,Bool.not_false]
        exact copies_only i _ (by omega) (by omega)
    · rw [ite_eq_right ha]
      obtain ⟨l,m,u,he⟩ := pair i (stripe true (start P i)) (by omega) (by omega)
      rw [he,middle_eq]
      refine ⟨true,l,u,(stripe false (start P i)).length,?_,?_⟩
      · rw [child,start_eq,he]
      · rw [child,start_eq,Bool.not_true]
        exact copies_only i _ (by omega) (by omega)

end ClockSpectra.DoubleLump
