import HeapBounds.FifteenProgram
import HeapBounds.TraceCompile

/-!
# Early comparison on a held thirty-one

The two programs choose the same continuation with the same labels.
This is asserted after exposing the required direction at the start
of the next fill. It need not hold one step earlier.

The proof first identifies the two indicator events on actual rank
assignments. We delete the second free key and project the order onto
the selected labels. No assumption about the interleaving is needed
beyond the structural checks of Frame.
-/
namespace HeapBounds.EarlyProgram
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.OrdinaryFifteen Finset
open scoped Classical
noncomputable section

abbrev Val := ℕ → ℕ

def Higher (v : Val) (x : ℕ) (l : Word) := ∀ i ∈ l, v x > v i

def Sorted (v : Val) (w : Word) := w.Pairwise (fun i j => v i > v j)

theorem sorted_word {n : ℕ} (σ : Ranks n) : Sorted (value σ) (word σ) := by
  unfold Sorted word
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt
  rw [List.getElem_ofFn,List.getElem_ofFn]
  simp only [value,dite_eq_left (Fin.isLt _),Fin.eta,Equiv.apply_symm_apply]
  exact Fin.rev_lt_rev.mpr lt

theorem head_lemma {v : Val} {w : Word} {x : ℕ} (s : Sorted v w) (hx : x ∈ w) :
    w.head? = some x ↔ ∀ i ∈ w, i ≠ x → v x > v i := by
  cases w with
  | nil => simp at hx
  | cons j l =>
    have top := (List.pairwise_cons.mp s).1
    simp only [List.head?_cons,Option.some.injEq]
    constructor
    · rintro rfl i hi ne
      exact top i ((List.mem_cons.mp hi).resolve_left ne)
    · intro h
      by_contra ne
      exact (not_lt_of_ge (top x ((List.mem_cons.mp hx).resolve_left (Ne.symm ne))).le)
        (h j List.mem_cons_self ne)

theorem head_iff_higher {v : Val} {w l : Word} {x : ℕ}
    (s : Sorted v w) (p : w.Perm (x :: l)) :
    w.head? = some x ↔ Higher v x l := by
  have nd : w.Nodup := s.imp (fun {i j} h e => by subst j; exact lt_irrefl (v i) h)
  have nx := (List.nodup_cons.mp (p.nodup nd)).1
  rw [head_lemma s (p.mem_iff.mpr List.mem_cons_self)]
  constructor
  · intro h i hi
    exact h _ (p.mem_iff.mpr (List.mem_cons_of_mem _ hi)) (fun e => nx (e ▸ hi))
  · intro h i hi ne
    exact h i ((List.mem_cons.mp (p.mem_iff.mp hi)).resolve_left ne)

theorem remove_front {x : ℕ} {l w : Word} (p : w.Perm (x :: l)) (hx : x ∉ l) :
    (right (key x) w).Perm l := by
  have q := p.filter (fun i => !key x i)
  have k : l.filter (fun i => !key x i) = l := by
    apply List.filter_eq_self.mpr
    intro i hi
    have ne : i ≠ x := fun e => hx (e ▸ hi)
    simp [key,ne]
  rw [List.filter_cons,k] at q
  simpa only [right,key,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,ite_false] using q

variable {p : Prog} {h : List Obs} (D : Frame p h)

def projected (σ : Ranks 31) := right (key D.y) (word σ)

def rest := D.six ++ D.seven ++ (D.u :: D.v)

theorem projected_perm (σ : Ranks 31) :
    (projected D σ).Perm (D.x :: D.t :: rest D) := by
  have e : (word σ).Perm (D.y :: D.x :: D.t :: rest D) :=
    (word_perm σ).trans D.labels.symm
  exact remove_front e (List.nodup_cons.mp (D.labels.symm.nodup List.nodup_range)).1

theorem old_perm (σ : Ranks 31) :
    (right (key D.x) (projected D σ)).Perm (D.t :: rest D) :=
  remove_front (projected_perm D σ)
    (List.nodup_cons.mp (List.nodup_cons.mp (D.labels.symm.nodup List.nodup_range)).2).1

theorem projected_mem {σ : Ranks 31} (hs : σ ∈ paths 31 p h) :
    projected D σ ∈ D.held.full := by
  have hm : word σ ∈ addKey D.y D.held.full := by
    rw [← D.full_support]
    exact mem_image_of_mem _ hs
  have fresh : Absent D.y 30 D.held.full := by
    apply pool_family (singleton_family D.x) D.held.absent _ _
    · intro w hw
      have e : w = [D.x] := by simpa [singletonKey] using hw
      simp [e,Shuffle.Pure,key,D.fresh.1.symm]
    · exact pool_family D.held.held D.held.partner D.absentT D.absentU
  exact ((mem_pool (singleton_family D.y) fresh _).mp hm).2

theorem branch_eq {σ : Ranks 31} (hs : σ ∈ paths 31 p h) :
    Higher (value σ) D.t (rest D) ↔ value σ D.t ≥ value σ D.u := by
  have s : Sorted (value σ) (right (key D.x) (projected D σ)) :=
    ((sorted_word σ).filter (fun i => !key D.y i)).filter (fun i => !key D.x i)
  have ty : (!key D.y D.t) = true := by
    have ne : D.t ≠ D.y := fun e => D.fresh.2.1 (e ▸ List.mem_cons_self)
    simp [key,ne]
  have uy : (!key D.y D.u) = true := by
    have ne : D.u ≠ D.y := fun e => D.fresh.2.2.1 (e ▸ List.mem_cons_self)
    simp [key,ne]
  have tl : D.t < 31 := List.mem_range.mp (D.labels.mem_iff.mp (by simp))
  have ul : D.u < 31 := List.mem_range.mp (D.labels.mem_iff.mp (by simp))
  rw [← head_iff_higher s (old_perm D σ),← word_order σ tl ul,
    ← position_filter (s := fun i => !key D.y i) ty uy]
  have e := D.held.branch_iff _ (projected_mem D hs)
  rw [branch,mem_filter,and_iff_right (projected_mem D hs)] at e
  exact e

theorem projected_sorted (σ : Ranks 31) : Sorted (value σ) (projected D σ) :=
  (sorted_word σ).filter (fun i => !key D.y i)

theorem higher_cons {v : Val} {x y : ℕ} {l : Word} :
    Higher v x (y::l) ↔ v x > v y ∧ Higher v x l := by simp [Higher]

theorem higher_append {v : Val} {x : ℕ} {l r : Word} :
    Higher v x (l++r) ↔ Higher v x l ∧ Higher v x r := by
  simp only [Higher,List.forall_mem_append]

theorem top_t {σ : Ranks 31} (hs : σ ∈ paths 31 p h) :
    (projected D σ).head? = some D.t ↔
      value σ D.t > value σ D.x ∧ value σ D.t ≥ value σ D.u := by
  rw [head_iff_higher (projected_sorted D σ)
      ((projected_perm D σ).trans (List.Perm.swap D.t D.x (rest D))),
    higher_cons, branch_eq D hs]

theorem loss_iff {σ : Ranks 31} (hs : σ ∈ paths 31 p h) :
    projected D σ ∈ above D.x D.t D.held.full ↔
      value σ D.t ≥ value σ D.u ∧ value σ D.x > value σ D.t := by
  have s : Sorted (value σ) (right (key D.x) (projected D σ)) :=
    (projected_sorted D σ).filter (fun i => !key D.x i)
  rw [above,below,mem_filter,branch,mem_filter,and_iff_right (projected_mem D hs),
    head_iff_higher s (old_perm D σ),branch_eq D hs,
    head_iff_higher (projected_sorted D σ) (projected_perm D σ),higher_cons]
  exact ⟨fun a => ⟨a.1,a.2.1⟩,fun a => ⟨a.1,a.2,fun i hi =>
    lt_trans ((branch_eq D hs).mpr a.1 i hi) a.2⟩⟩

theorem select_perm {s : Side} {x : ℕ} {l r w : Word} (perm : w.Perm (x :: (l++r)))
    (hl : Shuffle.Pure s true l) (hr : Shuffle.Pure s false r) (ne : x ∉ r) :
    (left (plus x s) w).Perm (x :: l) := by
  have a : l.filter (plus x s) = l := List.filter_eq_self.mpr (by
    intro i hi
    simp [plus,hl i hi])
  have b : r.filter (plus x s) = [] := List.filter_eq_nil_iff.mpr (by
    intro i hi
    have e : i ≠ x := fun g => ne (g ▸ hi)
    simp [plus,hr i hi,key,e])
  have q := perm.filter (plus x s)
  rw [List.filter_cons,List.filter_append,a,b] at q
  simpa [left,plus,key] using q

theorem drop_head {w l : Word} {x : ℕ}
    (perm : w.Perm (x::l)) (eq : w.head? = some x) : w.tail.Perm l := by
  cases w with
  | nil => simp at eq
  | cons i w => simp at eq; subst i; exact List.Perm.cons_inv perm

theorem saving_iff_higher {σ : Ranks 31} (top : (projected D σ).head? = some D.t) :
    saving D.x D.r (left (plus D.x D.s) (projected D σ).tail) ↔
      Higher (value σ) D.x D.six ∧ ¬Higher (value σ) D.x D.seven := by
  have perm := drop_head ((projected_perm D σ).trans (List.Perm.swap D.t D.x (rest D))) top
  have a := select_perm (l := D.six++D.seven) perm
    (fun i hi => D.sideT i (List.mem_cons_of_mem _ hi)) D.sideU D.fresh.2.2.2.2
  have b := select_perm a D.side6 D.side7 (fun e =>
    D.fresh.2.2.2.1 (List.mem_cons_of_mem _ (List.mem_append_right _ e)))
  have s : Sorted (value σ) (left (plus D.x D.s) (projected D σ).tail) :=
    ((projected_sorted D σ).tail).filter (plus D.x D.s)
  have t : Sorted (value σ) (left (plus D.x D.r) (left (plus D.x D.s)
      (projected D σ).tail)) := s.filter (plus D.x D.r)
  rw [saving,beats,head_iff_higher s a,head_iff_higher t b,higher_append]
  tauto

theorem savings_iff {σ : Ranks 31} (hs : σ ∈ paths 31 p h) :
    projected D σ ∈ D.held.saved ↔
      value σ D.t ≥ value σ D.u ∧ Higher (value σ) D.x D.six ∧
        ¬Higher (value σ) D.x D.seven := by
  change projected D σ ∈ (below D.t D.held.full).filter (fun w =>
    saving D.x D.r (left (plus D.x D.s) w.tail)) ↔ _
  rw [mem_filter,below,mem_filter,and_iff_right (projected_mem D hs)]
  constructor
  · rintro ⟨ht,hx⟩
    exact ⟨((top_t D hs).mp ht).2,(saving_iff_higher D ht).mp hx⟩
  · rintro ⟨hu,hi,lo⟩
    have ht : (projected D σ).head? = some D.t := by
      refine (top_t D hs).mpr ⟨?_,hu⟩
      by_contra ne
      apply lo
      intro i hmem
      exact lt_of_lt_of_le ((branch_eq D hs).mpr hu i
        (List.mem_append_left _ (List.mem_append_right _ hmem))) (le_of_not_gt ne)
    exact ⟨ht,(saving_iff_higher D ht).mpr ⟨hi,lo⟩⟩

/-- Maxima certified by the comparison log. -/
structure Covers (h : List Obs) (x : ℕ) (l : Word) : Prop where
  mem : x ∈ l
  dominates : ∀ i ∈ l, Above h x i

theorem Covers.maximal {x : ℕ} {l : Word} (c : Covers h x l)
    {σ : Ranks 31} (hs : σ ∈ paths 31 p h) (i : ℕ) (hi : i ∈ l) :
    value σ i ≤ value σ x := by
  have pre := (mem_paths σ).mp hs
  exact Adaptive.Above.le (c.dominates i hi) ((replay pre (value σ)).mp pre)

theorem Covers.higher {x : ℕ} {l : Word} (c : Covers h x l)
    {σ : Ranks 31} (hs : σ ∈ paths 31 p h) (y : ℕ) :
    Higher (value σ) y l ↔ value σ y > value σ x :=
  ⟨fun a => a x c.mem,fun a i hi => lt_of_le_of_lt (c.maximal hs i hi) a⟩

/-- The two triples under the promoted seven, and the root of the other seven. -/
structure Groups (D : Frame p h) where
  a : Triple
  b : Triple
  sibling : ℕ
  parts : D.six.Perm (a.keys ++ b.keys)
  topA : Covers h a.root a.keys
  topB : Covers h b.root b.keys
  topS : Covers h sibling D.seven

/-- The same attached continuation is used in each program. The ready flag
records whether the key inserted into the six beats the sibling root.
A low insertion leaves that test to the continuation. -/
structure Next where
  low : Block → Prog
  ready : Block → Bool → Prog
  guard : Block → Prog
  partner : Prog

def regular (x t s : ℕ) (k : Next) (z : Block) :=
  if z.known then
    greater x t (k.guard z) (greater x s (k.ready z true) (k.ready z false))
  else k.low z

def early (x t s : ℕ) (k : Next) (z : Block) :=
  if z.known then
    greater x s (greater x t (k.guard z) (k.ready z true)) (k.ready z false)
  else k.low z

/-- A local substitution preserves the output and the test-label check,
including when both programs continue with further adaptive comparisons. -/
structure Change (v : Val) (a b : Prog) (g : ℝ) : Prop where
  output : a.run v = b.run v
  cost : (a.cost v : ℝ) - b.cost v = g
  uses : a.Uses v (List.range 31) ↔ b.Uses v (List.range 31)

namespace Change
variable {v : Val} {a b : Prog} {g : ℝ} {i j : ℕ}

theorem same (a : Prog) (v : Val) : Change v a a 0 := ⟨rfl,sub_self _,Iff.rfl⟩

theorem yes (act : Change v a b g) (gt : v i > v j) (c d : Prog) :
    Change v (greater i j a c) (greater i j b d) g := by
  constructor
  · simp only [greater_run,gt,ite_true,act.output]
  · simp only [greater_cost,gt,ite_true,Nat.cast_add,add_sub_add_left_eq_sub,act.cost]
  · have no : ¬v j ≥ v i := not_le_of_gt gt
    simp only [greater,Prog.Uses,no,ite_false,act.uses]

theorem no (act : Change v a b g) (le : ¬v i > v j) (c d : Prog) :
    Change v (greater i j c a) (greater i j d b) g := by
  constructor
  · simp only [greater_run,le,ite_false,act.output]
  · simp only [greater_cost,le,ite_false,Nat.cast_add,add_sub_add_left_eq_sub,act.cost]
  · have ge : v j ≥ v i := le_of_not_gt le
    simp only [greater,Prog.Uses,ge,ite_true,act.uses]

end Change

def fee (v : Val) (x t s : ℕ) : ℝ :=
  (if v x > v s then 0 else 1) - (if v x > v t then 1 else 0)

theorem reorder {v : Val} {x t s : ℕ} (xt : x ∈ List.range 31) (tt : t ∈ List.range 31)
    (st : s ∈ List.range 31) (ts : v t > v s) (k : Next) (z : Block) (ok : z.known) :
    Change v (regular x t s k z) (early x t s k z) (fee v x t s) := by
  by_cases win : v x > v t <;> by_cases over : v x > v s
  all_goals try exact False.elim (over (lt_trans ts win))
  all_goals
    constructor
    · simp only [regular,early,ok,ite_true,greater_run,win,over,ite_false]
    · simp only [regular,early,ok,ite_true,greater_cost,win,over,ite_false,fee,
        Nat.cast_add,Nat.cast_one]
      ring
    · simp only [regular,early,ok,ite_true,greater,Prog.Uses,ge_iff_le,← not_lt,ite_not,
        win,over,ite_false,xt,tt,st,true_and]

section Insert
variable {v : Val} {x t s : ℕ} (xt : x ∈ List.range 31) (tt : t ∈ List.range 31)
    (st : s ∈ List.range 31) (ts : v t > v s) (k : Next)

include xt tt st ts in
theorem put_change (a b : Triple) (hi lo : ℕ) (small : v hi ≤ v a.root) :
    Change v (put7 x hi lo a b (regular x t s k)) (put7 x hi lo a b (early x t s k))
      (if v x > v a.root then fee v x t s else 0) := by
  unfold put7
  by_cases win : v x > v a.root
  · rw [ite_eq_left win]
    apply Change.yes _ (lt_of_le_of_lt small win)
    apply Change.yes _ win
    exact reorder xt tt st ts k _ rfl
  · rw [ite_eq_right win]
    by_cases over : v x > v hi
    · apply Change.yes _ over
      apply Change.no _ win
      exact Change.same _ _
    · apply Change.no _ over
      exact Change.same _ _

include xt tt st ts in
theorem down_change (a b : Triple) (max : ∀ i ∈ a.keys, v i ≤ v a.root) :
    Change v (down7 x a b (regular x t s k)) (down7 x a b (early x t s k))
      (if v x > v a.root then fee v x t s else 0) := by
  have left := put_change xt tt st ts k a b a.first a.other
    (max _ (by simp [Triple.keys]))
  have right := put_change xt tt st ts k a b a.other a.first
    (max _ (by simp [Triple.keys]))
  unfold down7
  split
  · exact left
  · by_cases lead : v a.first > v a.other
    · exact left.yes lead _ _
    · exact right.no lead _ _
end Insert

variable (G : Groups D) (k : Next)

/-- Resolve the choice of triple before using any saved leaf mark. -/
def insertSix (next : Block → Prog) : Prog :=
  greater G.a.root G.b.root (down7 D.x G.a G.b next) (down7 D.x G.b G.a next)

/-- Baseline and changed program start at the comparison of t with u. -/
def baseline :=
  greater D.u D.t k.partner (insertSix D G (regular D.x D.t G.sibling k))

def modified :=
  greater D.u D.t k.partner (insertSix D G (early D.x D.t G.sibling k))

def gain (v : Val) : ℝ :=
  (if v D.t ≥ v D.u ∧ Higher v D.x D.six ∧ ¬Higher v D.x D.seven then 1 else 0)
  - (if v D.t ≥ v D.u ∧ v D.x > v D.t then 1 else 0)

theorem six_max {σ : Ranks 31} (hs : σ ∈ paths 31 p h) :
    Higher (value σ) D.x D.six ↔
      value σ D.x > value σ G.a.root ∧ value σ D.x > value σ G.b.root := by
  rw [← G.topA.higher hs,← G.topB.higher hs,← higher_append]
  unfold Higher
  simp only [G.parts.mem_iff]

theorem gain_under {σ : Ranks 31} (hs : σ ∈ paths 31 p h)
    (hu : value σ D.t ≥ value σ D.u) :
    gain D (value σ) =
      if Higher (value σ) D.x D.six then fee (value σ) D.x D.t G.sibling else 0 := by
  by_cases six : Higher (value σ) D.x D.six
  · by_cases over : value σ D.x > value σ G.sibling <;>
      simp [gain,hu,six,G.topS.higher hs,over,fee]
  · have nx : ¬value σ D.x > value σ D.t := by
      intro e
      apply six
      intro i hi
      exact lt_trans ((branch_eq D hs).mpr hu i
        (List.mem_append_left _ (List.mem_append_left _ hi))) e
    simp [gain,hu,six,nx]

theorem change_under {σ : Ranks 31} (hs : σ ∈ paths 31 p h)
    (hu : value σ D.t ≥ value σ D.u) :
    Change (value σ)
      (insertSix D G (regular D.x D.t G.sibling k))
      (insertSix D G (early D.x D.t G.sibling k))
      (gain D (value σ)) := by
  have xt : D.x ∈ List.range 31 := D.labels.mem_iff.mp (by simp)
  have tt : D.t ∈ List.range 31 := D.labels.mem_iff.mp (by simp)
  have st : G.sibling ∈ List.range 31 := D.labels.mem_iff.mp (by simp [G.topS.mem])
  have ts := (branch_eq D hs).mpr hu G.sibling
    (List.mem_append_left _ (List.mem_append_right _ G.topS.mem))
  rw [gain_under D G hs hu,six_max D G hs]
  unfold insertSix
  by_cases left : value σ G.a.root > value σ G.b.root
  · rw [and_iff_left_of_imp (fun hx => lt_trans left hx)]
    apply Change.yes _ left
    have c := down_change xt tt st ts k G.a G.b (G.topA.maximal hs)
    by_cases e : value σ D.x > value σ G.a.root <;> simp [e] at c ⊢ <;> exact c
  · rw [and_iff_right_of_imp (fun hx => lt_of_le_of_lt (le_of_not_gt left) hx)]
    apply Change.no _ left
    have c := down_change xt tt st ts k G.b G.a (G.topB.maximal hs)
    by_cases e : value σ D.x > value σ G.b.root <;> simp [e] at c ⊢ <;> exact c

/-- Conditional on a concrete prefix, both programs preserve the entire
continuation output, and the cost difference is the signed indicator.
The attachment points are arbitrary programs on original key labels. -/
theorem pointwise {σ : Ranks 31} (hs : σ ∈ paths 31 p h) :
    Change (value σ) (baseline D G k) (modified D G k) (gain D (value σ)) := by
  by_cases hu : value σ D.t ≥ value σ D.u
  · exact (change_under D G k hs hu).no (not_lt_of_ge hu) _ _
  · have e : gain D (value σ) = 0 := by simp [gain,hu]
    rw [e]
    exact (Change.same _ _).yes (lt_of_not_ge hu) _ _

/-- Exact mean difference of comparison counts on the true conditional
rank space. The contribution of the branch probability is included. -/
theorem program_gain :
    (∑ σ ∈ paths 31 p h,
      (((baseline D G k).cost (value σ) : ℝ) - (modified D G k).cost (value σ))) /
        (paths 31 p h).card = 1/58 := by
  rw [← D.rank_gain]
  congr 1
  apply sum_congr rfl
  intro σ hs
  rw [(pointwise D G k hs).cost]
  change gain D (value σ) = (if projected D σ ∈ D.held.saved then (1 : ℝ) else 0) -
    (if projected D σ ∈ above D.x D.t D.held.full then (1 : ℝ) else 0)
  simp only [gain,savings_iff D hs,loss_iff D hs]

/-- Equality of information is stronger than equality of the output.
Even with a continuation that discards some marks, two assignments give
the same transcript for one program exactly when they do for the other. -/
def SameInfo (v w : Val) (a b : Prog) : Prop :=
  trace a v = trace a w ↔ trace b v = trace b w

namespace SameInfo

variable {v w : Val} {i j : ℕ} {a b c d : Prog}

theorem step_iff (v w : Val) (i j : ℕ) (a b : Prog) :
    trace (greater i j a b) v = trace (greater i j a b) w ↔
    ((v i > v j ↔ w i > w j) ∧
      if v i > v j then trace a v = trace a w else trace b v = trace b w) := by
  by_cases hv : v j ≥ v i <;> by_cases hw : w j ≥ w i
  · simp [greater,trace,test,hv,hw,not_lt_of_ge hv,not_lt_of_ge hw]
  · simp [greater,trace,test,hv,hw,not_lt_of_ge hv,lt_of_not_ge hw]
  · simp [greater,trace,test,hv,hw,lt_of_not_ge hv,not_lt_of_ge hw]
  · simp [greater,trace,test,hv,hw,lt_of_not_ge hv,lt_of_not_ge hw]

theorem step (yes : v i > v j → w i > w j → SameInfo v w a b)
    (no : ¬v i > v j → ¬w i > w j → SameInfo v w c d) :
    SameInfo v w (greater i j a c) (greater i j b d) := by
  rw [SameInfo,step_iff,step_iff]
  apply and_congr_right
  intro e
  split
  · rename_i t; exact yes t (e.mp t)
  · rename_i t; exact no t (mt e.mpr t)

theorem common (yes : SameInfo v w a b) (no : SameInfo v w c d) :
    SameInfo v w (greater i j a c) (greater i j b d) :=
  step (fun _ _ => yes) (fun _ _ => no)

theorem swapped {x t s : ℕ} (ts : v t > v s) (ts' : w t > w s) (z : Block) :
    SameInfo v w (regular x t s k z) (early x t s k z) := by
  unfold regular early SameInfo
  split
  · simp only [step_iff]
    by_cases u : v x > v t
    · have r := lt_trans ts u
      by_cases u' : w x > w t
      · simp [u,u',r,lt_trans ts' u']
      · simp [u,u',r]
    · by_cases u' : w x > w t
      · have r' := lt_trans ts' u'
        by_cases r : v x > v s <;> simp [u,u',r,r']
      · by_cases r : v x > v s <;> simp [u,u',r]
  · rfl

theorem descent {x t s : ℕ} (ts : v t > v s) (ts' : w t > w s) (m n : Triple) :
    SameInfo v w (down7 x m n (regular x t s k)) (down7 x m n (early x t s k)) := by
  have pair (hi lo : ℕ) :
      SameInfo v w (put7 x hi lo m n (regular x t s k)) (put7 x hi lo m n (early x t s k)) :=
    common (common (swapped k ts ts' _) (swapped k ts ts' _)) (swapped k ts ts' _)
  unfold down7
  split
  · exact pair _ _
  · exact common (pair _ _) (pair _ _)

end SameInfo

theorem same_information {σ τ : Ranks 31} (hs : σ ∈ paths 31 p h) (ht : τ ∈ paths 31 p h) :
    SameInfo (value σ) (value τ) (baseline D G k) (modified D G k) := by
  have mem : G.sibling ∈ rest D :=
    List.mem_append_left _ (List.mem_append_right _ G.topS.mem)
  apply SameInfo.step
  · intro _ _; exact Iff.rfl
  · intro no no'
    have ts := (branch_eq D hs).mpr (le_of_not_gt no) G.sibling mem
    have ts' := (branch_eq D ht).mpr (le_of_not_gt no') G.sibling mem
    exact SameInfo.common (SameInfo.descent k ts ts' _ _) (SameInfo.descent k ts ts' _ _)

/-- Exact identity of conditional fibres, including any continuation. -/
theorem same_fibre {σ : Ranks 31} (hs : σ ∈ paths 31 p h) :
    (paths 31 p h).filter (fun τ =>
      trace (baseline D G k) (value σ) = trace (baseline D G k) (value τ)) =
    (paths 31 p h).filter (fun τ =>
      trace (modified D G k) (value σ) = trace (modified D G k) (value τ)) := by
  apply filter_congr
  exact fun _ ht => same_information D G k hs ht

end
end HeapBounds.EarlyProgram

#print axioms HeapBounds.EarlyProgram.pointwise
#print axioms HeapBounds.EarlyProgram.program_gain
#print axioms HeapBounds.EarlyProgram.same_fibre
