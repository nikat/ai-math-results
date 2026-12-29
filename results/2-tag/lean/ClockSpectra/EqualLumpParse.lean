import ClockSpectra.EqualLumpScan
import ClockSpectra.DoubleLump

/-! Parse the two stripes of an equal-incidence pair. -/
namespace ClockSpectra.EqualLump
open Profile (Rules)
open DoubleLump

def first : W → Bool
  | [] => false
  | x::w => if x=2 then first w else decide (x=1)

def readRow (z : Bool) (w v : W) : Row :=
  ⟨z,firstRun w,middle w,w.length-firstRun w-middle w-2,v.length⟩

theorem read_pad (z j : Bool) (l m u v : Nat) :
    first (pad l (pack initial j m) u) = j ∧
    readRow z (pad l (pack initial j m) u) (C v) = ⟨z,l,m,u,v⟩ := by
  let w := pad l (pack initial j m) u
  have e : first w = j ∧ middle w = m := by
    unfold w pad pack
    induction l with
    | zero =>
      change first (initial j++C m++initial (!j)++C u) = j ∧
        middle (initial j++C m++initial (!j)++C u) = m
      cases j
      · exact ⟨rfl,first_run true m (C u)⟩
      · exact ⟨rfl,first_run false m (C u)⟩
    | succ l ih =>
      rw [show C (l+1)=2::C l from List.replicate_succ ..,List.cons_append,List.cons_append,
        first,ite_eq_left rfl,middle,ite_eq_left rfl]
      exact ih
  have hf : firstRun w = l := by
    unfold w pad pack
    rw [←List.append_assoc (C l) (initial j ++ C m) _,←List.append_assoc (C l) (initial j) _]
    rw [List.append_assoc (C l ++ initial j),List.append_assoc (C l ++ initial j),first_run]
  have hl : w.length = l+1+m+1+u := by
    simp [w,pad,pack,initial];omega
  exact ⟨e.1,show readRow z w (C v) = _ by
    rw [readRow,hf,e.2,hl,C_len,show l+1+m+1+u-l-m-2 = u by omega]⟩

theorem both (w : W) (ha : w.count 0=1) (hb : w.count 1=1) :
    ∃ j l m u, w = pad l (pack initial j m) u := by
  obtain ⟨p,q,rfl⟩ := List.append_of_mem (List.count_pos_iff.mp (show 0<w.count 0 by omega))
  rw [List.count_append,List.count_cons] at ha hb
  simp at ha hb
  by_cases hp : p.count 1 = 1
  · obtain ⟨l,m,he⟩ := single false p (by change p.count 0=0;omega) hp
    have hq := copies_only false q (by change q.count 0=0;omega) (by change q.count 1=0;omega)
    refine ⟨true,l,m,q.length,?_⟩
    rw [pad,pack,←hq]
    simp [he,initial,pad]
  · obtain ⟨m,u,he⟩ := single false q (by change q.count 0=0;omega) (by change q.count 1=1;omega)
    have hp' := copies_only false p (by change p.count 0=0;omega) (by change p.count 1=0;omega)
    refine ⟨false,p.length,m,u,?_⟩
    rw [pad,pack,←hp']
    simp [he,initial,pad]

abbrev Balanced (P : Rules) := P 2 = [2] ∧
  (P 0).count 0 = 1 ∧ (P 0).count 1 = 1 ∧ (P 1).count 0 = 1 ∧ (P 1).count 1 = 1
def arity (P : Rules) (i : Bool) :=
  (stripe false (start P i)).count 0 + (stripe false (start P i)).count 1
def z (P : Rules) (i : Bool) := decide (arity P i = 0)
def order (P : Rules) : Order := fun i => first (stripe (z P i) (start P i))
def rows (P : Rules) : Rows := fun i => readRow (z P i) (stripe (z P i) (start P i))
    (stripe (!z P i) (start P i))

variable {P : Rules} {i : Bool}
theorem facts (h : Balanced P) (i : Bool) :
    (start P i).count 0 = 1 ∧ (start P i).count 1 = 1 := by
  cases i
  · exact ⟨h.2.1,h.2.2.1⟩
  · exact ⟨h.2.2.2.1,h.2.2.2.2⟩

theorem valid (h : Balanced P) : Valid P initial := by
  refine ⟨h.1,?_,fun i => by simp [initial]⟩
  intro i
  have := Trace.length_counts (start P i)
  obtain ⟨ha,hb⟩ := facts h i
  rw [H,start_eq]
  change 1 < _
  omega

theorem by_stripe (h : Balanced P) (i : Bool) :
    (stripe false (start P i)).count 0 + (stripe true (start P i)).count 0 = 1 ∧
    (stripe false (start P i)).count 1 + (stripe true (start P i)).count 1 = 1 :=
  ⟨(Binary.count_stripe ..).trans (facts h i).1,(Binary.count_stripe ..).trans (facts h i).2⟩

theorem lumped (h : Balanced P) (ha : arity P i ≠ 1) :
    Active P initial i (order P i) (rows P i) := by
  obtain ⟨h₀,h₁⟩ := by_stripe h i
  have hx : (stripe (z P i) (start P i)).count 0 = 1 ∧
      (stripe (z P i) (start P i)).count 1 = 1 ∧
      (stripe (!z P i) (start P i)).count 0 = 0 ∧
      (stripe (!z P i) (start P i)).count 1 = 0 := by
    by_cases e : arity P i = 0 <;> simp [z,e] <;> unfold arity at ha e <;> omega
  obtain ⟨j,l,m,u,e⟩ := both _ hx.1 hx.2.1
  have g := copies_only false _ hx.2.2.1 hx.2.2.2
  obtain ⟨h₁,h₂⟩ := read_pad (z P i) j l m u (stripe (!z P i) (start P i)).length
  rw [order,rows,e,g,h₁,h₂]
  constructor
  · rw [child,start_eq];exact e
  · rw [child,start_eq];exact g

theorem split (h : Balanced P) (ha : arity P i = 1) :
    Separated P initial i false := by
  obtain ⟨h₀,h₁⟩ := by_stripe h i
  unfold arity at ha
  by_cases e : (stripe false (start P i)).count 0 = 1
  · obtain ⟨l,u,hl⟩ := single true (stripe false (start P i)) (by change List.count 1 _ = 0;omega) e
    obtain ⟨r,v,hr⟩ := single false (stripe true (start P i))
      (by change List.count 0 _ = 0;omega) (by change List.count 1 _ = 1;omega)
    exact ⟨false,l,u,r,v,by rw [child,start_eq];exact hl,by rw [child,start_eq];exact hr⟩
  · obtain ⟨l,u,hl⟩ := single true (stripe true (start P i))
      (by change List.count 1 _ = 0;omega) (by change List.count 0 _ = 1;omega)
    obtain ⟨r,v,hr⟩ := single false (stripe false (start P i))
      (by change List.count 0 _ = 0;omega) (by change List.count 1 _ = 1;omega)
    exact ⟨true,l,u,r,v,by rw [child,start_eq];exact hl,by rw [child,start_eq];exact hr⟩
end ClockSpectra.EqualLump
