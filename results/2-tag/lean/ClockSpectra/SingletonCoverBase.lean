import ClockSpectra.Decision
import ClockSpectra.OddGeneral
import ClockSpectra.RadixGeneral

/-! Passing failures of the remaining singleton tests back to any ordering
of the three letters. -/
namespace ClockSpectra.Decision.SingletonCover
open Profile
variable {P : Rules} {i j k : Letter}

structure Triple (i j k : Letter) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k

theorem Triple.swap (h : Triple i j k) : Triple i k j := ⟨h.ik,h.ij,h.jk.symm⟩
theorem Triple.cover (h : Triple i j k) : ∀ x, x=i ∨ x=j ∨ x=k :=
  (by decide : ∀ a b c : Letter, a ≠ b → a ≠ c → b ≠ c → ∀ x, x=a ∨ x=b ∨ x=c)
    i j k h.ij h.ik h.jk

def name (t : Letter × Letter) (x : Letter) := transpose t.1 2 (transpose t.2 1 x)
theorem Triple.names (h : Triple i j k) :
    ∃ t ∈ NonErase.axes, name t 0=i ∧ name t 1=j ∧ name t 2=k :=
  (by decide : ∀ a b c : Letter, a ≠ b → a ≠ c → b ≠ c →
    ∃ t ∈ NonErase.axes, name t 0=a ∧ name t 1=b ∧ name t 2=c)
    i j k h.ij h.ik h.jk

theorem size (P : Rules) (t : Letter × Letter) (a : Letter) :
    (NonErase.normalize P t a).length=(P (name t a)).length := by
  simp [NonErase.normalize,exchange,name]
theorem counts (P : Rules) (t : Letter × Letter) (a b : Letter) :
    (NonErase.normalize P t a).count b=(P (name t a)).count (name t b) := by
  simp only [NonErase.normalize,count_exchange,name]
theorem normalized_proper (h : Prune.Proper P) (t : Letter × Letter) :
    Prune.Proper (NonErase.normalize P t) := by
  simp only [Prune.Proper,Prune.gap,Prune.entry,counts]
  refine ⟨fun a => h.1 _,fun a b ne => h.2 _ _ ?_⟩
  exact (by decide : ∀ i j a b : Letter, a ≠ b → name (i,j) a ≠ name (i,j) b) t.1 t.2 a b ne

theorem all_eq (w : List Letter) (a : Letter) (h : ∀ x ∈ w, x=a) :
    w=List.replicate (w.count a) a := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hx := h x (by simp)
    subst x
    simp only [List.count_cons,beq_self_eq_true,ite_true,List.replicate_succ]
    rw [←ih (fun x hx => h x (by simp [hx]))]

theorem pure_eq (w : List Letter) (a : Letter) (h : w.count a=w.length) :
    w=List.replicate w.length a := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    have hw := List.count_le_length (a:=a) (l:=w)
    simp only [List.count_cons,beq_iff_eq,List.length_cons] at h
    split at h
    next he => subst x;rw [List.length_cons,List.replicate_succ,←ih (by omega)]
    next => omega

theorem normalized_pure {t : Letter × Letter} {a b : Letter} {n : Nat}
    (h : P (name t a) = List.replicate n (name t b)) :
    NonErase.normalize P t a = List.replicate n b := by
  have hl : (NonErase.normalize P t a).length=n := by rw [size,h,List.length_replicate]
  have hc : (NonErase.normalize P t a).count b=n := by rw [counts,h];simp
  exact (pure_eq _ _ (hc.trans hl.symm)).trans (by rw [hl])

structure Context (P : Rules) : Prop extends Unresolved P where
  drop : Prune.removeOne P = none
  odd : ∀ i j, OddGeneral.check (NonErase.normalize P (i,j)) = false
  radix : ∀ i j, RadixGeneral.check (NonErase.normalize P (i,j)) = false
  period : ∀ i j, let Q := NonErase.normalize P (i,j)
    Extra.sourceTest Q 0 1=true → ((Q 1).count 1=0 ∨ Extra.sourceTest Q 1 0=true) → False

theorem Context.no_link (h : Context P) (ne : i ≠ j) (hi : (P i).count i=2)
    (hj : (P j).count j=2) : j ∉ P i := by
  intro he
  apply List.find?_eq_none.mp h.drop i (Prune.mem_letters i)
  exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr
    ⟨j,Prune.mem_letters _,decide_eq_true ⟨ne,.inr ⟨Nat.le_of_eq hi.symm,Nat.le_of_eq hj.symm,he⟩⟩⟩))

theorem Context.feeds (h : Context P) (hi : (P i).count i=2) :
    ∃ j, i ≠ j ∧ j ∈ P i := by
  apply Classical.byContradiction
  intro he
  have ht := all_eq (P i) i (fun x hx =>
    Classical.byContradiction (fun hn => he ⟨x,Ne.symm hn,hx⟩))
  rw [hi] at ht
  exact h.noDoubling i ht

theorem Context.longer (h : Context P) (hi : (P i).count i=2) : 2<(P i).length := by
  have hh := List.count_le_length (a:=i) (l:=P i)
  by_cases he : (P i).length=2
  · have hw := pure_eq _ _ (hi.trans he.symm)
    rw [he] at hw
    exact False.elim (h.noDoubling i hw)
  · omega

theorem Context.even (h : Context P) (t : Triple i j k) (hi : (P i).count i=2)
    (hj : i ∉ P j) (hk : i ∉ P k) :
    ((↑((P j).count j):Int)*((P k).count k:Int) -
      ((P j).count k:Int)*((P k).count j:Int))%2 ≠ 1 := by
  intro ho
  obtain ⟨⟨a,b⟩,_,ea,eb,ec⟩ := t.names
  have hn := h.odd a b
  have hl := h.longer hi
  have he : NonErase.normalize P (a,b) 0 ≠ [0,0] := by
    intro hq
    have hs := size P (a,b) 0
    rw [hq,ea,List.length_cons,List.length_cons,List.length_nil] at hs
    omega
  apply Bool.eq_false_iff.mp hn
  apply OddGeneral.check_complete (normalized_proper h.proper _) he
  · rw [counts,ea,hi]
  · rw [counts,eb,ea,List.count_eq_zero_of_not_mem hj]
  · rw [counts,ec,ea,List.count_eq_zero_of_not_mem hk]
  · simpa only [OddSink.data,OddSink.Data.det,counts,ea,eb,ec] using ho

theorem Context.no_radix (h : Context P) (t : Triple i j k) (hi : (P i).count i=2)
    (hj : P j=[k]) (hk : P k=[j,j]) : False := by
  obtain ⟨⟨a,b⟩,_,ea,eb,ec⟩ := t.names
  apply Bool.eq_false_iff.mp (h.radix a b)
  apply RadixGeneral.check_complete
  constructor
  · rw [counts,ea,hi]
  · rw [size,ea];exact h.longer hi
  · exact normalized_pure (n:=1) (by rw [eb,ec,hj];rfl)
  · exact normalized_pure (n:=2) (by rw [eb,ec,hk];rfl)

end ClockSpectra.Decision.SingletonCover
