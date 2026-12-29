import HeapBounds.EarlyLaw

/-!
# Conditioning the held shuffle on a comparison transcript

Restricting the observed comparisons to the two groups gives their
families of admissible orders. Deleting a known maximum removes all
comparisons incident to it. This also handles the relation between the
two sevens whose maximum is the held root.
-/
namespace HeapBounds.Shuffle.Early
open Finset
open scoped Classical
noncomputable section

def orders (a : Word) (h : List Obs) : Orders :=
  a.permutations.toFinset.filter fun w => Compatible w h

def withinSide (s : Side) (h : List Obs) := h.filter fun e => s e.left

def withoutKey (z : ℕ) (h : List Obs) :=
  h.filter fun e => e.left != z && e.right != z

def Untouched (z : ℕ) (h : List Obs) : Prop :=
  ∀ e ∈ h, e.left ≠ z ∧ e.right ≠ z

variable {a b : Word} {s : Side} {h : List Obs} {v : Bool} {m z : ℕ}

theorem mem_orders (w : Word) :
    w ∈ orders a h ↔ w.Perm a ∧ Compatible w h := by
  simp [orders,List.mem_permutations]

theorem orders_family (h : List Obs) (ha : Pure s v a) (hm : a.length = m) :
    Family s v m (orders a h) := by
  intro w hw
  have p := (mem_orders _).mp hw |>.1
  exact ⟨fun i hi => ha i (p.mem_iff.mp hi),p.length_eq.trans hm⟩

theorem orders_avoid (h : List Obs) (ha : z ∉ a) (hm : a.length = m) :
    Absent z m (orders a h) := by
  apply orders_family h _ hm
  intro i hi
  have hn : i ≠ z := fun e => ha (e ▸ hi)
  simp [key,hn]

theorem restrict_compatible (sep : Internal s h) (w : Word) :
    Compatible w h ↔ Compatible (left s w) (withinSide s h) ∧
      Compatible (right s w) (withinSide (opposite s) h) := by
  constructor
  · intro hw
    constructor
    · intro e he
      obtain ⟨he,hl⟩ := List.mem_filter.mp he
      exact (accepts_filter hl ((sep e he).symm.trans hl) w).mpr (hw e he)
    · intro e he
      obtain ⟨he,hl⟩ := List.mem_filter.mp he
      have hr : opposite s e.right = true := by simp only [opposite,← sep e he]; exact hl
      exact (accepts_filter hl hr w).mpr (hw e he)
  · rintro ⟨a,b⟩ e he
    cases hl : s e.left with
    | true =>
      exact (accepts_filter hl ((sep e he).symm.trans hl) w).mp
        (a e (List.mem_filter.mpr ⟨he,hl⟩))
    | false =>
      have u : opposite s e.left = true := by simp [opposite,hl]
      have v : opposite s e.right = true := by simp [opposite,← sep e he,hl]
      exact (accepts_filter u v w).mp (b e (List.mem_filter.mpr ⟨he,u⟩))

theorem orders_split (ha : Pure s true a) (hb : Pure s false b) (sep : Internal s h) :
    orders (a ++ b) h =
      pool (orders a (withinSide s h)) (orders b (withinSide (opposite s) h)) := by
  ext w
  rw [mem_pool (orders_family _ ha rfl) (orders_family _ hb rfl),
    mem_orders,mem_orders,mem_orders,restrict_compatible sep]
  constructor
  · rintro ⟨p,l,r⟩
    have e : left s (a ++ b) = a := by
      have f : b.filter s = [] := List.filter_eq_nil_iff.mpr fun i hi => by simp [hb i hi]
      simp [left,List.filter_eq_self.mpr ha,f]
    have g : right s (a ++ b) = b := by
      have f : a.filter (opposite s) = [] :=
        List.filter_eq_nil_iff.mpr fun i hi => by simp [opposite,ha i hi]
      have t : b.filter (opposite s) = b :=
        List.filter_eq_self.mpr fun i hi => by simp [opposite,hb i hi]
      change (a ++ b).filter (opposite s) = b
      rw [List.filter_append,f,t,List.nil_append]
    exact ⟨⟨e ▸ (show (left s w).Perm (left s (a ++ b)) from p.filter s),l⟩,
      ⟨g ▸ (show (right s w).Perm (right s (a ++ b)) from p.filter _),r⟩⟩
  · rintro ⟨⟨pl,l⟩,⟨pr,r⟩⟩
    exact ⟨(List.filter_append_perm s w).symm.trans (pl.append pr),l,r⟩


theorem orders_free (n : z ∉ a) (hu : Untouched z h) :
    orders (z :: a) h = addKey z (orders a h) := by
  have p : Pure (key z) true [z] := by simp [Pure,key]
  have q : Pure (key z) false a := by
    intro i hi
    have hn : i ≠ z := fun e => n (e ▸ hi)
    simp [key,hn]
  have i : Internal (key z) h := by
    intro e he
    simp [key,(hu e he).1,(hu e he).2]
  have lx : withinSide (key z) h = [] :=
    List.filter_eq_nil_iff.mpr fun e he => by simp [key,(hu e he).1]
  have rx : withinSide (opposite (key z)) h = h :=
    List.filter_eq_self.mpr fun e he => by simp [opposite,key,(hu e he).1]
  have one : orders [z] [] = singletonKey z := by
    ext w
    rw [mem_orders,List.perm_singleton]
    simp [Compatible,singletonKey]
  change orders ([z] ++ a) h = _
  rw [orders_split p q i,lx,rx,one]
  rfl

private theorem accept_below (w : Word) (e : Obs) (l : e.left ≠ z) (r : e.right ≠ z) :
    Accepts (z :: w) e ↔ Accepts w e := by
  simp [Accepts,List.idxOf_cons_ne _ l.symm,List.idxOf_cons_ne _ r.symm]

private theorem accept_at (w v : Word) (e : Obs) (t : e.left = z ∨ e.right = z) :
    Accepts (z :: w) e ↔ Accepts (z :: v) e := by
  by_cases l : e.left = z
  · simp [Accepts,l]
  · simp [Accepts,t.resolve_left l,List.idxOf_cons_ne _ (Ne.symm l)]

/-- Comparisons involving a known maximum impose no further constraints
on its tail. A single witness fixes all answers involving that key. -/
theorem orders_remove (ne : (orders a h).Nonempty) (top : Top (orders a h) z)
    (labels : a = z :: b) :
    residual (orders a h) z = orders b (withoutKey z h) := by
  subst a
  obtain ⟨v,hv⟩ := ne
  have t := top v hv
  cases v with
  | nil => simp at t
  | cons i v =>
    simp at t
    subst i
    have witness := ((mem_orders _).mp hv).2
    ext w
    rw [mem_residual,mem_orders,mem_orders]
    constructor
    · rintro ⟨pw,c⟩
      refine ⟨pw.cons_inv,?_⟩
      intro e he
      simp only [withoutKey,List.mem_filter,Bool.and_eq_true,bne_iff_ne] at he
      exact (accept_below w e he.2.1 he.2.2).mp (c e he.1)
    · rintro ⟨pw,c⟩
      refine ⟨pw.cons _,?_⟩
      intro e he
      by_cases f : e.left = z ∨ e.right = z
      · exact (accept_at w v e f).mpr (witness e he)
      · obtain ⟨l,r⟩ := not_or.mp f
        exact (accept_below w e l r).mpr (c e (by simp [withoutKey,he,l,r]))

theorem pool_components {A B : Orders} (ne : (pool A B).Nonempty) : A.Nonempty ∧ B.Nonempty := by
  obtain ⟨w,hw⟩ := ne
  obtain ⟨z,hz,_⟩ := mem_biUnion.mp hw
  obtain ⟨a,b⟩ := mem_product.mp hz
  exact ⟨⟨_,a⟩,⟨_,b⟩⟩


/-- A checkable certificate of domination from observed comparisons.
The two constructors for direct edges allow either comparison order. -/
inductive Above (h : List Obs) : ℕ → ℕ → Prop
  | refl (i : ℕ) : Above h i i
  | yes {i j : ℕ} : (⟨i,j,true⟩ : Obs) ∈ h → Above h i j
  | no {i j : ℕ} : (⟨j,i,false⟩ : Obs) ∈ h → Above h i j
  | trans {i j k : ℕ} : Above h i j → Above h j k → Above h i k

theorem Above.correct {i j : ℕ} (a : Above h i j) {w : Word} (c : Compatible w h) :
    w.idxOf i ≤ w.idxOf j := by
  induction a with
  | refl => exact le_rfl
  | yes e => simpa [Accepts,eq_comm] using c _ e
  | no e =>
    have f := c _ e
    simp [Accepts] at f
    omega
  | trans _ _ u v => exact u.trans v

/-- To supply either root condition of Frame it suffices to exhibit a
comparison path from the proposed maximum to each remaining label. -/
theorem top_of_paths (dom : ∀ i ∈ a, Above h z i) :
    Top (orders (z :: a) h) z := by
  intro w hw
  obtain ⟨pw,c⟩ := (mem_orders _).mp hw
  cases w with
  | nil => simp at pw
  | cons i w =>
    have hi : i ∈ z :: a := pw.mem_iff.mp (by simp)
    rcases List.mem_cons.mp hi with e|e
    · simp [e]
    by_cases q : i = z
    · simp [q]
    have f := (dom i e).correct c
    simp [List.idxOf_cons_ne _ q] at f

/-- The labels and comparisons of the two blocks before the held step.
The two free keys have not yet been compared. The only comparisons
crossing the internal seven/seven partition involve their winner t. -/
structure Frame (p : Prog) (h : List Obs) where
  x : ℕ
  y : ℕ
  t : ℕ
  u : ℕ
  six : Word
  seven : Word
  v : Word
  s : Side
  r : Side
  seen : Seen 31 p h
  length6 : six.length = 6
  length7 : seven.length = 7
  lengthV : v.length = 14
  labels : (y :: x :: ((t :: (six ++ seven)) ++ (u :: v))).Perm (List.range 31)
  freeX : Untouched x h
  freeY : Untouched y h
  sideT : Pure s true (t :: (six ++ seven))
  sideU : Pure s false (u :: v)
  side6 : Pure r true six
  side7 : Pure r false seven
  separate : Internal s h
  belowT : Internal r (withoutKey t (withinSide s h))
  maxT : Top (orders (t :: (six ++ seven)) (withinSide s h)) t
  maxU : Top (orders (u :: v) (withinSide (opposite s) h)) u

namespace Frame

variable {p : Prog} (D : Frame p h)

def TL := D.t :: (D.six ++ D.seven)
def UL := D.u :: D.v
def T := orders D.TL (withinSide D.s h)
def U := orders D.UL (withinSide (opposite D.s) h)
def childTrace := withoutKey D.t (withinSide D.s h)
def A := orders D.six (withinSide D.r D.childTrace)
def B := orders D.seven (withinSide (opposite D.r) D.childTrace)

theorem fresh : D.y ≠ D.x ∧ D.y ∉ D.TL ∧ D.y ∉ D.UL ∧ D.x ∉ D.TL ∧ D.x ∉ D.UL := by
  have nd : (D.y :: D.x :: (D.TL ++ D.UL)).Nodup := D.labels.symm.nodup List.nodup_range
  simp only [List.nodup_cons,List.mem_cons,List.mem_append,not_or] at nd
  tauto

/-- Exact support of an actual transcript, including both free keys. -/
theorem support :
    fibre 31 p h = addKey D.y (addKey D.x (pool D.T D.U)) := by
  have e : fibre 31 p h = orders (D.y :: D.x :: (D.TL ++ D.UL)) h := by
    ext w
    rw [D.seen.mem_fibre,mem_orders]
    exact and_congr ⟨fun g => g.trans D.labels.symm,fun g => g.trans D.labels⟩ Iff.rfl
  obtain ⟨yx,yt,yu,xt,xu⟩ := D.fresh
  have f : D.y ∉ D.x :: (D.TL ++ D.UL) := by simp [yx,yt,yu]
  have g : D.x ∉ D.TL ++ D.UL := by simp [xt,xu]
  rw [e,orders_free f D.freeY,orders_free g D.freeX]
  exact congrArg (fun F => addKey D.y (addKey D.x F)) (orders_split D.sideT D.sideU D.separate)

theorem existsOrders : D.T.Nonempty ∧ D.U.Nonempty := by
  have ne := D.seen.nonempty
  rw [D.support] at ne
  exact pool_components (pool_components (pool_components ne).2).2

theorem lengthT : D.TL.length = 14 := by simp [TL,D.length6,D.length7]
theorem lengthU : D.UL.length = 15 := by simp [UL,D.lengthV]

theorem held_residual : residual D.T D.t = pool D.A D.B := by
  unfold T
  rw [orders_remove D.existsOrders.1 D.maxT (show D.TL = D.t :: (D.six ++ D.seven) by rfl),
    orders_split D.side6 D.side7 D.belowT]
  rfl

theorem partner_residual :
    residual D.U D.u = orders D.v (withoutKey D.u (withinSide (opposite D.s) h)) :=
  orders_remove D.existsOrders.2 D.maxU rfl


/-- Construct the held model entirely from projected comparisons. -/
def held : Held where
  x := D.x
  t := D.t
  u := D.u
  s := D.s
  r := D.r
  T := D.T
  U := D.U
  six := D.A
  seven := D.B
  held := orders_family _ D.sideT D.lengthT
  partner := orders_family _ D.sideU D.lengthU
  topT := D.maxT
  topU := D.maxU
  existsT := D.existsOrders.1
  existsU := D.existsOrders.2
  freshT := orders_avoid _ D.fresh.2.2.2.1 D.lengthT
  freshU := orders_avoid _ D.fresh.2.2.2.2 D.lengthU
  first := orders_family _ D.side6 D.length6
  second := orders_family _ D.side7 D.length7
  rest := D.held_residual

theorem full_support : fibre 31 p h = addKey D.y D.held.full := D.support

theorem absentT : Absent D.y 14 D.held.T := orders_avoid _ D.fresh.2.1 D.lengthT
theorem absentU : Absent D.y 15 D.held.U := orders_avoid _ D.fresh.2.2.1 D.lengthU

/-- Every shuffled order has a unique ambient rank permutation that
realizes the transcript. The forward direction is the usual rank word. -/
def rankEquiv : {σ // σ ∈ paths 31 p h} ≃ {w // w ∈ addKey D.y D.held.full} := by
  let f : {σ // σ ∈ paths 31 p h} → {w // w ∈ addKey D.y D.held.full} :=
    fun σ => ⟨word σ.val,by rw [← D.full_support]; exact mem_image_of_mem _ σ.property⟩
  apply Equiv.ofBijective f
  constructor
  · intro σ τ eq
    exact Subtype.ext (word_injective _ (congrArg Subtype.val eq))
  · rintro ⟨w,hw⟩
    rw [← D.full_support] at hw
    obtain ⟨σ,hσ,e⟩ := mem_image.mp hw
    exact ⟨⟨σ,hσ⟩,Subtype.ext e⟩

theorem rankEquiv_apply (σ : {σ // σ ∈ paths 31 p h}) :
    (D.rankEquiv σ).val = word σ.val := rfl

/-- All the finite counts on the held thirty lift to actual ranks.
The factor of 31 comes from the last free key. -/
theorem multiplicity (E : Orders) (sub : E ⊆ D.held.full) :
    ((paths 31 p h).filter (fun σ => right (key D.y) (word σ) ∈ E)).card = 31 * E.card :=
  D.held.rank_multiplicity D.fresh.1 D.absentT D.absentU p h D.full_support E sub

theorem rank_gain :
    (∑ σ ∈ paths 31 p h,
      ((if right (key D.y) (word σ) ∈ D.held.saved then (1 : ℝ) else 0) -
       (if right (key D.y) (word σ) ∈ above D.x D.t D.held.full then (1 : ℝ) else 0))) /
        (paths 31 p h).card = 1/58 :=
  D.held.rank_gain D.fresh.1 D.absentT D.absentU p h D.full_support

end Frame
end
end HeapBounds.Shuffle.Early

#print axioms HeapBounds.Shuffle.Early.top_of_paths
#print axioms HeapBounds.Shuffle.Early.Frame.held_residual
#print axioms HeapBounds.Shuffle.Early.Frame.partner_residual
#print axioms HeapBounds.Shuffle.Early.Frame.rankEquiv
#print axioms HeapBounds.Shuffle.Early.Frame.rank_gain

