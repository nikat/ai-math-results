import MSSC.ReplayScaled

/-! Exact multiplicities for the two tags. A cover may contain repeated cuts.
Only positivity of the resulting counts is used in the refinement step. -/
namespace MSSC.RAM.Flow.EmitK
open Mixed MSSC.Cells

variable {n β k q W : Nat} {f g : Table n} {m : Mem}

def count (β k : Nat) (f g : Table n) (cs : Groups (Cut n)) (i : Index n) (b : Nat) :=
  (cs.flatten.filter fun x => decide (x.1 = i ∧ tags β f g k i x.2 = (b : Int))).length

def Stored (β k : Nat) (f g : Table n) (cs : Groups (Cut n)) (m : Mem) :=
  ∀ i : Index n, ∀ b : Nat, b < 2 →
    m (recordAddr n i.val+1+b) = ↑(count β k f g cs i b)

section Count
variable (β k : Nat) (f g : Table n) (cs ds : Groups (Cut n)) (i : Index n) (b : Nat)

@[simp] theorem count_nil : count β k f g [] i b = 0 := rfl

theorem count_append :
    count β k f g (cs ++ ds) i b = count β k f g cs i b + count β k f g ds i b := by
  rw [count,List.flatten_append,List.filter_append,List.length_append]
  rfl

theorem count_le : count β k f g cs i b ≤ cs.flatten.length :=
  List.length_filter_le _ _

theorem count_pos :
    0 < count β k f g cs i b ↔ ∃ a, (i,a) ∈ cs.flatten ∧ tags β f g k i a = (b : Int) := by
  constructor
  · intro pos
    obtain ⟨⟨j,a⟩,hx⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp pos)
    obtain ⟨hm,test⟩ := List.mem_filter.mp hx
    obtain ⟨e,t⟩ := of_decide_eq_true test
    change j = i at e
    subst j
    exact ⟨a,hm,t⟩
  · rintro ⟨a,ha,e⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨ha,decide_eq_true ⟨rfl,e⟩⟩)

theorem count_fits (size : cs.flatten.length ≤ 2^q) (width : q+2 ≤ W) :
    Data W (↑(count β k f g cs i b)) :=
  Nat.le_trans (Kron.width_of_pow (Nat.le_trans (count_le β k f g cs i b) size)) width

end Count

section Finish
variable {α : Type} {r : α → Int}

theorem closed_pending_le (t : Trial r) (cs : Groups α) :
    (closed t cs).flatten.length + (pending t cs).flatten.length ≤ cs.flatten.length := by
  induction cs with
  | nil => simp [closed,pending]
  | cons c cs ih =>
    have := List.length_filter_le t.keep c
    unfold closed pending at *
    cases e : good t c <;> simp [e] at ih ⊢ <;> omega

theorem finish_le (ts : List (Trial r)) (cs : Groups α) :
    (finish ts cs).flatten.length ≤ cs.flatten.length := by
  induction ts generalizing cs with
  | nil => exact Nat.le_trans (Nat.le_add_right ..) (closed_pending_le (Trial.exact r) cs)
  | cons t ts ih =>
    rw [show finish (t :: ts) cs = closed t cs ++ finish ts (pending t cs) by
      simp [finish,passes,List.append_assoc], List.flatten_append, List.length_append]
    exact Nat.le_trans (Nat.add_le_add_left (ih _) _) (closed_pending_le t cs)

theorem mem_finish (ts : List (Trial r)) (cs : Groups α)
    (pos : ∀ x ∈ cs.flatten, 0 ≤ r x) (x : α) :
    x ∈ (finish ts cs).flatten ↔ x ∈ cs.flatten ∧ r x = 0 := by
  constructor
  · intro hx
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hx
    obtain ⟨inCs,moment⟩ := finish_spec (V := fun y => y ∈ cs.flatten) ts cs
      (fun d hd y hy => List.mem_flatten.mpr ⟨d,hd,hy⟩) c hc
    exact ⟨inCs x hm,zeroMoment c (fun y hy => pos y (inCs y hy)) moment x hm⟩
  · exact fun h => finish_keeps ts cs x h.1 h.2

end Finish

local notation "R" => residual β f g k (AxisK.minima n m)

private theorem slack_eq (i a : Index n) :
    R (i,a) = Refine.pref β k f a + Refine.pref β k g (other i a) - m (recordAddr n i.val) := by
  rw [residual,slack,← Covering.prefix_other]
  rfl

theorem nonnegative (curr : Refine.Current β k f g m) : ∀ x, Legal x → 0 ≤ R x := by
  rintro ⟨i,a⟩ ha
  rw [slack_eq]
  exact Int.sub_nonneg_of_le ((curr.minima i).2 a ha)

theorem tag_iff {cs : Groups (Cut n)}
    (win : ∀ x, x ∈ cs.flatten ↔ Legal x ∧ R x = 0)
    (i : Index n) (b : Nat) :
    0 < count β k f g cs i b ↔ Refine.Tag β k f g i (m (recordAddr n i.val)) b := by
  rw [count_pos]
  simp only [win,slack_eq,Int.sub_eq_zero,Refine.Tag,and_assoc]
  rfl

theorem counts {cs : Groups (Cut n)}
    (curr : Refine.Current β k f g m) (stored : Stored β k f g cs m)
    (win : ∀ x, x ∈ cs.flatten ↔ Legal x ∧ R x = 0)
    (size : cs.flatten.length ≤ 2^q) (width : q+2 ≤ W) :
    Refine.Counts W β k f g m := by
  have atBit (i : Index n) (b : Nat) (hb : b < 2) :
      let v := m (recordAddr n i.val+1+b)
      (0 < v ↔ Refine.Tag β k f g i (m (recordAddr n i.val)) b) ∧
      0 ≤ v ∧ Data W v := by
    dsimp only
    rw [stored i b hb]
    exact ⟨by rw [← tag_iff win i b]; omega,Int.natCast_nonneg _,
      count_fits β k f g cs i b size width⟩
  have zero := fun i => atBit i 0 (by decide)
  have one := fun i => atBit i 1 (by decide)
  exact ⟨curr,fun i => (zero i).1,fun i => (one i).1,
    fun i => ⟨(zero i).2.1,(one i).2.1⟩,fun i => ⟨(zero i).2.2,(one i).2.2⟩⟩

theorem finish_counts (cover : Cover (@Legal n)) (ts : List (Trial R))
    (curr : Refine.Current β k f g m)
    (stored : Stored β k f g (finish ts cover.groups) m)
    (size : cover.groups.flatten.length ≤ 2^q) (width : q+2 ≤ W) :
    Refine.Counts W β k f g m := by
  have legal (x) (hx : x ∈ cover.groups.flatten) : Legal x := by
    obtain ⟨c,hc,hm⟩ := List.mem_flatten.mp hx
    exact cover.legal c hc x hm
  apply counts curr stored _ (Nat.le_trans (finish_le ..) size) width
  intro x
  rw [mem_finish ts cover.groups (fun y hy => nonnegative curr y (legal y hy))]
  exact and_congr ⟨legal x,cover.complete x⟩ Iff.rfl

end MSSC.RAM.Flow.EmitK
