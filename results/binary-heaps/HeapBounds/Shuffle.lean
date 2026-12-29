import HeapBounds.Model

/-!
Descending words of input labels represent rank assignments. A transcript
prefix is a list of actual comparisons, carrying both labels and an answer.
The sample space is finite throughout. Conditional probabilities are ratios
of cardinalities and conditional expectations are sums divided by the size
of a nonempty fibre.
-/
namespace HeapBounds.Shuffle
open Finset
abbrev Word := List ℕ

/-- Largest key first. -/
def word {n : ℕ} (σ : Ranks n) : Word :=
  List.ofFn fun i : Fin n => (σ.symm i.rev).val

theorem word_injective (n : ℕ) : Function.Injective (word (n := n)) := by
  intro σ τ eq
  have h := List.ofFn_injective eq
  ext i
  have he : σ.symm (σ i) = τ.symm (σ i) :=
    Fin.ext (by simpa using congrFun h (σ i).rev)
  exact congrArg Fin.val (by simpa using (congrArg τ he).symm : σ i = τ i)

theorem word_perm {n : ℕ} (σ : Ranks n) : (word σ).Perm (List.range n) := by
  have d : (word σ).Nodup := by
    apply List.nodup_ofFn.mpr
    intro i j eq
    simpa using congrArg Fin.rev (σ.symm.injective (Fin.ext eq))
  apply (List.perm_ext_iff_of_nodup d List.nodup_range).mpr
  intro x
  rw [word,List.mem_ofFn,List.mem_range]
  constructor
  · rintro ⟨i,rfl⟩
    exact Fin.isLt _
  · intro hx
    exact ⟨(σ ⟨x,hx⟩).rev,by simp⟩

theorem word_surjective {n : ℕ} {w : Word} (hw : w.Perm (List.range n)) :
    ∃ σ : Ranks n, word σ = w := by
  have len : n = w.length := by simpa using hw.length_eq.symm
  have nd := hw.symm.nodup List.nodup_range
  let g : Fin n → Fin n := fun i =>
    ⟨w.get (Fin.cast len i.rev),List.mem_range.mp (hw.mem_iff.mp (List.get_mem _ _))⟩
  have gi : Function.Injective g := by
    intro i j eq
    have h := Fin.cast_injective len (nd.get_inj_iff.mp (congrArg Fin.val eq))
    simpa using congrArg Fin.rev h
  let τ := Equiv.ofBijective g (Finite.injective_iff_bijective.mp gi)
  refine ⟨τ.symm,?_⟩
  apply List.ext_getElem
  · simp [word,len]
  · intro i hi hi'
    have hi'' : i < n := by omega
    simp only [word,List.getElem_ofFn]
    change (g (Fin.rev ⟨i,hi''⟩)).val = _
    simp [g]

theorem word_position {n : ℕ} (σ : Ranks n) (i : Fin n) :
    (word σ).idxOf i.val = (σ i).rev.val := by
  have nd := (word_perm σ).symm.nodup List.nodup_range
  have hi : (σ i).rev.val < (word σ).length := by
    rw [word,List.length_ofFn]
    exact Fin.isLt _
  have e : (word σ)[(σ i).rev.val] = i.val := by
    simp only [word,List.getElem_ofFn]
    change (σ.symm (σ i).rev.rev).val = _
    simp
  simpa only [e] using nd.idxOf_getElem _ hi

theorem word_order {n x y : ℕ} (σ : Ranks n) (hx : x < n) (hy : y < n) :
    (word σ).idxOf x ≤ (word σ).idxOf y ↔ value σ x ≥ value σ y := by
  rw [word_position σ ⟨x,hx⟩,word_position σ ⟨y,hy⟩]
  simp only [value,dite_eq_left hx,dite_eq_left hy]
  exact Fin.rev_le_rev


structure Obs where
  left : ℕ
  right : ℕ
  answer : Bool
  deriving DecidableEq

def test (v : ℕ → ℕ) (i j : ℕ) : Obs :=
  ⟨i,j,decide (v i ≥ v j)⟩

def trace : Prog → (ℕ → ℕ) → List Obs
  | .pure _, _ => []
  | .cmp i j a b, v => test v i j :: if v i ≥ v j then trace a v else trace b v

def Answers (v : ℕ → ℕ) (e : Obs) : Prop :=
  e.answer = decide (v e.left ≥ v e.right)

theorem trace_length (p : Prog) (v : ℕ → ℕ) : (trace p v).length = p.cost v := by
  induction p with
  | pure t => rfl
  | cmp i j a b ha hb =>
    by_cases h : v i ≥ v j <;> simp [trace,Prog.cost,h,ha,hb,add_comm]

/-- A transcript must be reachable. Conditional on that, exactly the
individual answers matter, even though both labels may be adaptive. -/
theorem replay {p : Prog} {u : ℕ → ℕ} {H : List Obs}
    (reachable : H <+: trace p u) (v : ℕ → ℕ) :
    H <+: trace p v ↔ ∀ e ∈ H, Answers v e := by
  induction p generalizing H with
  | pure t =>
    simp [trace] at reachable
    simp [reachable]
  | cmp i j a b ha hb =>
    cases H with
    | nil => simp
    | cons e H =>
      rw [trace,List.cons_prefix_cons] at reachable ⊢
      obtain ⟨rfl,reach⟩ := reachable
      by_cases hu : u i ≥ u j <;> by_cases hv : v i ≥ v j
      · rw [ite_eq_left hu] at reach
        simp [test, hu, hv, ha reach, Answers]
      · simp [test, hu, hv, Answers]
      · simp [test, hu, hv, Answers]
      · rw [ite_eq_right hu] at reach
        simp [test, hu, hv, hb reach, Answers]

theorem labels_used {p : Prog} {u : ℕ → ℕ} {s : List ℕ} (safe : p.Uses u s) :
    ∀ e ∈ trace p u, e.left ∈ s ∧ e.right ∈ s := by
  induction p with
  | pure _ => simp [trace]
  | cmp i j a b ha hb =>
    rw [Prog.Uses] at safe
    intro e he
    rw [trace,List.mem_cons] at he
    rcases he with rfl | tail
    · exact ⟨safe.1,safe.2.1⟩
    · by_cases h : u i ≥ u j
      · simp only [h,ite_true] at safe tail
        exact ha safe.2.2 e tail
      · simp only [h,ite_false] at safe tail
        exact hb safe.2.2 e tail

def Accepts (w : Word) (e : Obs) : Prop :=
  e.answer = decide (w.idxOf e.left ≤ w.idxOf e.right)

def Compatible (w : Word) (H : List Obs) : Prop :=
  ∀ e ∈ H, Accepts w e

/-- A prefix of an actual good comparison program, on admissible labels. -/
def Seen (n : ℕ) (p : Prog) (H : List Obs) : Prop :=
  ∃ σ : Ranks n, H <+: trace p (value σ) ∧
    ∀ e ∈ H, e.left < n ∧ e.right < n

theorem seen_of_good {n : ℕ} {p : Prog} {t : Tree} {H : List Obs}
    (ft : Fits n t) (gp : Good n t p) {σ : Ranks n}
    (prefixH : H <+: trace p (value σ)) : Seen n p H := by
  refine ⟨σ,prefixH,?_⟩
  intro e he
  have he' := labels_used (gp σ).2.2.2 e (prefixH.subset he)
  exact ⟨ft.2 _ he'.1,ft.2 _ he'.2⟩

theorem Seen.compatible {n : ℕ} {p : Prog} {H : List Obs} (h : Seen n p H)
    (σ : Ranks n) : H <+: trace p (value σ) ↔ Compatible (word σ) H := by
  obtain ⟨_,reach,bounds⟩ := h
  rw [replay reach]
  unfold Compatible
  refine forall_congr' fun e => forall_congr' fun he => ?_
  simp only [Answers,Accepts,word_order σ (bounds e he).1 (bounds e he).2]


noncomputable section

open scoped Classical

def paths (n : ℕ) (p : Prog) (H : List Obs) : Finset (Ranks n) :=
  univ.filter fun σ => H <+: trace p (value σ)

def fibre (n : ℕ) (p : Prog) (H : List Obs) : Finset Word :=
  (paths n p H).image word

theorem mem_paths {n p H} (σ : Ranks n) :
    σ ∈ paths n p H ↔ H <+: trace p (value σ) := by
  simp [paths]

theorem Seen.nonempty {n p H} (h : Seen n p H) : (fibre n p H).Nonempty := by
  obtain ⟨σ,hs,_⟩ := h
  exact ⟨word σ,mem_image.mpr ⟨σ,(mem_paths σ).mpr hs,rfl⟩⟩

/-- This is an equality of supports, not just a one-sided implication.
In particular no extra comparison information is attributed to the prefix. -/
theorem Seen.mem_fibre {n p H} (h : Seen n p H) (w : Word) :
    w ∈ fibre n p H ↔ w.Perm (List.range n) ∧ Compatible w H := by
  rw [fibre,mem_image]
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    exact ⟨word_perm σ,(h.compatible σ).mp ((mem_paths σ).mp hσ)⟩
  · rintro ⟨hw,hc⟩
    obtain ⟨σ,rfl⟩ := word_surjective hw
    exact ⟨σ,(mem_paths σ).mpr ((h.compatible σ).mpr hc),rfl⟩

theorem fibre_card (n p H) : (fibre n p H).card = (paths n p H).card :=
  card_image_of_injective _ (word_injective n)

/-- Uniform conditional expectation of every statistic on the compatible
orders. The left-hand side uses actual rank assignments of the program. -/
theorem conditional_word_average (n p H) (f : Word → ℝ) :
    (∑ σ ∈ paths n p H, f (word σ)) / (paths n p H).card =
      (∑ w ∈ fibre n p H, f w) / (fibre n p H).card := by
  rw [fibre_card,fibre,sum_image (word_injective n).injOn]

theorem conditional_event_card (n p H) (E : Word → Prop) [DecidablePred E] :
    ((paths n p H).filter fun σ => E (word σ)).card =
      ((fibre n p H).filter E).card := by
  rw [fibre,filter_image,card_image_of_injective _ (word_injective n)]

end


/-- A side is a predicate on labels. The other side is its complement. -/
abbrev Side := ℕ → Bool
def left (s : Side) (w : Word) := w.filter s
def right (s : Side) (w : Word) := w.filter fun i => !s i

def Pure (s : Side) (v : Bool) (w : Word) : Prop := ∀ i ∈ w, s i = v

def weaves : Word → Word → Finset Word
  | [], v => {v}
  | x :: xs, [] => {x :: xs}
  | x :: xs, y :: ys =>
    ((weaves xs (y :: ys)).image (x :: ·)) ∪
      ((weaves (x :: xs) ys).image (y :: ·))
termination_by u v => u.length + v.length

theorem mem_weaves {s : Side} {u v : Word} (hu : Pure s true u) (hv : Pure s false v)
    (w : Word) : w ∈ weaves u v ↔ left s w = u ∧ right s w = v := by
  have eql (z : Word) : left s z = z ↔ Pure s true z := List.filter_eq_self
  have eqr (z : Word) : right s z = z ↔ Pure s false z := by
    simp [right,List.filter_eq_self,Pure]
  have nilL (z : Word) : left s z = [] ↔ Pure s false z := by
    simp [left,List.filter_eq_nil_iff,Pure]
  have nilR (z : Word) : right s z = [] ↔ Pure s true z := by
    simp [right,List.filter_eq_nil_iff,Pure]
  induction u, v using weaves.induct generalizing w with
  | case1 v =>
    rw [weaves,mem_singleton]
    constructor
    · rintro rfl
      exact ⟨(nilL _).mpr hv,(eqr _).mpr hv⟩
    · rintro ⟨a,b⟩
      exact ((eqr _).mpr ((nilL _).mp a)).symm.trans b
  | case2 x xs =>
    rw [weaves,mem_singleton]
    constructor
    · rintro rfl
      exact ⟨(eql _).mpr hu,(nilR _).mpr hu⟩
    · rintro ⟨a,b⟩
      exact ((eql _).mpr ((nilR _).mp b)).symm.trans a
  | case3 x xs y ys ih₁ ih₂ =>
    have hx := hu x (by simp)
    have hy := hv y (by simp)
    have hxs : Pure s true xs := fun i hi => hu i (by simp [hi])
    have hys : Pure s false ys := fun i hi => hv i (by simp [hi])
    rw [weaves,mem_union,mem_image,mem_image]
    constructor
    · rintro (⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)
      · obtain ⟨a,b⟩ := (ih₁ hxs hv z).mp hz
        simp [left,right,hx] at a b ⊢
        exact ⟨a,b⟩
      · obtain ⟨a,b⟩ := (ih₂ hu hys z).mp hz
        simp [left,right,hy] at a b ⊢
        exact ⟨a,b⟩
    · intro h
      cases w with
      | nil => simp [left] at h
      | cons z zs =>
        cases hz : s z with
        | true =>
          simp [left,right,hz] at h
          exact Or.inl ⟨zs,(ih₁ hxs hv zs).mpr ⟨h.1.2,h.2⟩,by rw [h.1.1]⟩
        | false =>
          simp [left,right,hz] at h
          exact Or.inr ⟨zs,(ih₂ hu hys zs).mpr ⟨h.1,h.2.2⟩,by rw [h.2.1]⟩


theorem cons_injective (x : ℕ) : Function.Injective (fun w : Word => x :: w) :=
  fun _ _ he => (List.cons.inj he).2

theorem card_weaves {s : Side} {u v : Word} (hu : Pure s true u) (hv : Pure s false v) :
    (weaves u v).card = (u.length + v.length).choose u.length := by
  induction u, v using weaves.induct with
  | case1 v => simp [weaves]
  | case2 x xs => simp [weaves]
  | case3 x xs y ys ih₁ ih₂ =>
    have ne : x ≠ y := by
      intro eq
      have a := hu x (by simp)
      have b := hv y (by simp)
      simp [eq,b] at a
    have dis : Disjoint ((weaves xs (y :: ys)).image (x :: ·))
        ((weaves (x :: xs) ys).image (y :: ·)) := by
      rw [disjoint_left]
      intro w hw hw'
      obtain ⟨_,_,rfl⟩ := mem_image.mp hw
      obtain ⟨_,_,eq⟩ := mem_image.mp hw'
      exact ne (List.cons.inj eq.symm).1
    rw [weaves,card_union_of_disjoint dis,card_image_of_injective _ (cons_injective _),
      card_image_of_injective _ (cons_injective _),
      ih₁ (fun i hi => hu i (by simp [hi])) hv,ih₂ hu (fun i hi => hv i (by simp [hi]))]
    simp only [List.length_cons, Nat.succ_add, Nat.add_succ]
    exact (Nat.choose_succ_succ _ _).symm

def pool (A B : Finset Word) :=
  (A ×ˢ B).biUnion fun z => weaves z.1 z.2

/-- A family of admissible internal orders. It may be the linear
extensions of any poset, or an arbitrary subset of these extensions. -/
def Family (s : Side) (side : Bool) (m : ℕ) (A : Finset Word) : Prop :=
  ∀ u ∈ A, Pure s side u ∧ u.length = m

section
variable {s : Side} {m n : ℕ} {A B : Finset Word}

theorem mem_pool (a : Family s true m A) (b : Family s false n B) (w : Word) :
    w ∈ pool A B ↔ left s w ∈ A ∧ right s w ∈ B := by
  rw [pool,mem_biUnion]
  constructor
  · rintro ⟨⟨u,v⟩,huv,hw⟩
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    obtain ⟨hl,hr⟩ := (mem_weaves (a u hu).1 (b v hv).1 w).mp hw
    exact ⟨hl.symm ▸ hu,hr.symm ▸ hv⟩
  · rintro ⟨hu,hv⟩
    exact ⟨(_, _),mem_product.mpr ⟨hu,hv⟩,
      (mem_weaves (a _ hu).1 (b _ hv).1 _).mpr ⟨rfl,rfl⟩⟩

theorem pool_disjoint (a : Family s true m A) (b : Family s false n B) :
    (↑(A ×ˢ B) : Set (Word × Word)).PairwiseDisjoint (fun z => weaves z.1 z.2) := by
  intro p hp q hq ne
  rw [Function.onFun,disjoint_left]
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  obtain ⟨hc,hd⟩ := mem_product.mp hq
  intro w hw hw'
  obtain ⟨x,y⟩ := (mem_weaves (a _ ha).1 (b _ hb).1 w).mp hw
  obtain ⟨x',y'⟩ := (mem_weaves (a _ hc).1 (b _ hd).1 w).mp hw'
  exact ne (Prod.ext (x.symm.trans x') (y.symm.trans y'))

theorem card_pool (a : Family s true m A) (b : Family s false n B) :
    (pool A B).card = A.card * B.card * (m+n).choose m := by
  rw [pool,card_biUnion (pool_disjoint a b),← card_product]
  apply sum_const_nat
  intro z hz
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  rw [card_weaves (a _ ha).1 (b _ hb).1,(a _ ha).2,(b _ hb).2]

theorem sum_pool (a : Family s true m A) (b : Family s false n B) (f : Word → ℝ) :
    (∑ w ∈ pool A B, f w) =
      ∑ u ∈ A, ∑ v ∈ B, ∑ w ∈ weaves u v, f w := by
  rw [pool,sum_biUnion (pool_disjoint a b),sum_product]


/-- Largest key belongs to the first family. -/
def takes (s : Side) (w : Word) : Prop := ∃ x xs, w = x :: xs ∧ s x = true

open scoped Classical

theorem weave_left {x : ℕ} {xs v : Word} (hu : Pure s true (x :: xs))
    (hv : Pure s false v) :
    (weaves (x :: xs) v).filter (takes s) = (weaves xs v).image (x :: ·) := by
  have hx := hu x (by simp)
  have hs : Pure s true xs := fun i hi => hu i (by simp [hi])
  ext w
  rw [mem_filter,mem_image,mem_weaves hu hv]
  constructor
  · rintro ⟨⟨l,r⟩,z,zs,rfl,hz⟩
    simp [left,right,hz] at l r
    exact ⟨zs,(mem_weaves hs hv _).mpr ⟨l.2,r⟩,by rw [l.1]⟩
  · rintro ⟨zs,hw,rfl⟩
    obtain ⟨l,r⟩ := (mem_weaves hs hv _).mp hw
    simp [left,right] at l r
    exact ⟨by simp [left,right,hx,l,r],x,zs,rfl,hx⟩

theorem card_weave_left {u v : Word} (hu : Pure s true u) (hv : Pure s false v) :
    (u.length + v.length) * ((weaves u v).filter (takes s)).card =
      (weaves u v).card * u.length := by
  cases u with
  | nil =>
    have h : ¬ takes s v := by
      rintro ⟨i,is,rfl,hi⟩
      exact Bool.false_ne_true ((hv i (by simp)).symm.trans hi)
    simp [weaves,h]
  | cons x xs =>
    rw [weave_left hu hv,card_image_of_injective _ (cons_injective _),
      card_weaves hu hv,card_weaves (fun i hi => hu i (by simp [hi])) hv,
      List.length_cons,Nat.succ_add]
    exact Nat.add_one_mul_choose_eq _ _

/-- Exact cross-multiplied probability. The inner orders need not have
equal numbers of extensions, and neither family need have a fixed top. -/
theorem card_pool_left (a : Family s true m A) (b : Family s false n B) :
    (m+n) * ((pool A B).filter (takes s)).card = (pool A B).card * m := by
  have dis : (↑(A ×ˢ B) : Set (Word × Word)).PairwiseDisjoint
      (fun z => (weaves z.1 z.2).filter (takes s)) := by
    intro p hp q hq hne
    exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) (pool_disjoint a b hp hq hne)
  rw [pool,filter_biUnion,card_biUnion dis,card_biUnion (pool_disjoint a b),mul_sum,sum_mul]
  apply sum_congr rfl
  intro z hz
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  simpa only [(a _ ha).2,(b _ hb).2] using card_weave_left (a _ ha).1 (b _ hb).1

theorem pool_probability (a : Family s true m A) (b : Family s false n B)
    (ha : A.Nonempty) (hb : B.Nonempty) (hs : 0 < m+n) :
    (((pool A B).filter (takes s)).card : ℝ) / (pool A B).card =
      (m : ℝ) / (m+n : ℝ) := by
  have pos : 0 < (pool A B).card := by
    rw [card_pool a b]
    exact Nat.mul_pos (Nat.mul_pos (card_pos.mpr ha) (card_pos.mpr hb))
      (Nat.choose_pos (Nat.le_add_right _ _))
  have pos' : 0 < (m : ℝ) + n := by exact_mod_cast hs
  apply (div_eq_div_iff (by positivity) pos'.ne').mpr
  rw [mul_comm, mul_comm (m : ℝ)]
  exact_mod_cast card_pool_left a b


/-- Remove a specified maximal key after conditioning on its identity. -/
def residual (A : Finset Word) (x : ℕ) : Finset Word :=
  (A.filter fun w => w.head? = some x).image List.tail

theorem mem_residual (A : Finset Word) (x : ℕ) (xs : Word) :
    xs ∈ residual A x ↔ x :: xs ∈ A := by
  simp only [residual,mem_image,mem_filter]
  constructor
  · rintro ⟨w,⟨hw,hx⟩,rfl⟩
    cases w <;> simp at hx
    exact hx ▸ hw
  · intro h
    exact ⟨x :: xs,⟨h,rfl⟩,rfl⟩

theorem family_residual {side : Bool} (a : Family s side (m+1) A) (x : ℕ) :
    Family s side m (residual A x) := by
  intro w hw
  obtain ⟨hp,hl⟩ := a _ ((mem_residual _ _ _).mp hw)
  exact ⟨fun i hi => hp i (by simp [hi]), Nat.succ.inj hl⟩

/-- Exact posterior support, deleting the winner in its component only.
Both directions hold for arbitrary families and a specified winner. -/
theorem residual_left (a : Family s true (m+1) A) (b : Family s false n B)
    (x : ℕ) (hx : s x = true) :
    residual (pool A B) x = pool (residual A x) B := by
  ext w
  simp only [mem_residual,mem_pool a b,mem_pool (family_residual a x) b]
  simp [left,right,hx]

theorem residual_right (a : Family s true m A) (b : Family s false (n+1) B)
    (y : ℕ) (hy : s y = false) :
    residual (pool A B) y = pool A (residual B y) := by
  ext w
  simp only [mem_residual,mem_pool a b,mem_pool a (family_residual b y)]
  simp [left,right,hy]

/-- The map deleting a known winner is a bijection. This identity
transfers the uniform law, not merely its support. -/
theorem residual_image (A : Finset Word) (x : ℕ) :
    (A.filter fun w => w.head? = some x) = (residual A x).image (x :: ·) := by
  ext w
  simp only [mem_filter,mem_image,mem_residual]
  cases w <;> simp
  aesop

theorem residual_sum (A : Finset Word) (x : ℕ) (f : Word → ℝ) :
    (∑ w ∈ A.filter (fun w => w.head? = some x), f w.tail) =
      ∑ w ∈ residual A x, f w := by
  rw [residual_image,sum_image (cons_injective x).injOn]
  rfl

/-- All possible orders in a component have a common maximum. -/
def Top (A : Finset Word) (x : ℕ) : Prop := ∀ w ∈ A, w.head? = some x

theorem head_of_pure_top {side : Bool} {x : ℕ} (a : Family s side m A)
    (top : Top A x) (ha : A.Nonempty) : s x = side := by
  obtain ⟨w,hw⟩ := ha
  have hx := top _ hw
  cases w with
  | nil => simp at hx
  | cons i is =>
    simp at hx
    exact hx ▸ (a _ hw).1 i (by simp)

theorem head_iff (a : Family s true m A) (b : Family s false n B)
    {x y : ℕ} (ax : Top A x) (by' : Top B y) (w : Word) (hw : w ∈ pool A B) :
    (w.idxOf x ≤ w.idxOf y ↔ takes s w) ∧ (takes s w ↔ w.head? = some x) := by
  obtain ⟨l,r⟩ := (mem_pool a b w).mp hw
  have hx := head_of_pure_top a ax ⟨_,l⟩
  have hy := head_of_pure_top b by' ⟨_,r⟩
  have ne : y ≠ x := by intro e; rw [e,hx] at hy; contradiction
  have lh := ax _ l
  have rh := by' _ r
  cases w with
  | nil => simp [left] at lh
  | cons i is =>
    cases hi : s i with
    | true =>
      simp [left,hi] at lh
      subst i
      simp [takes,hx]
    | false =>
      simp [right,hi] at rh
      subst i
      simp [takes,hy,ne,List.idxOf_cons_ne _ ne]
end


/-- Projecting a descending word onto one side preserves all comparison
answers involving two retained labels. -/
theorem position_filter {s : Side} {x y : ℕ} (hx : s x = true) (hy : s y = true)
    (w : Word) :
    (w.filter s).idxOf x ≤ (w.filter s).idxOf y ↔ w.idxOf x ≤ w.idxOf y := by
  induction w with
  | nil => simp
  | cons i is ih =>
    by_cases ex : i = x
    · subst i
      simp [hx]
    by_cases ey : i = y
    · subst i
      simp [hy,List.idxOf_cons_ne _ ex]
    cases hi : s i <;> simp [hi,List.idxOf_cons_ne _ ex,List.idxOf_cons_ne _ ey,ih]

/-- An actual transcript whose every comparison is internal to one side.
The partition itself may have been chosen using the transcript. -/
def Internal (s : Side) (H : List Obs) : Prop :=
  ∀ e ∈ H, s e.left = s e.right

theorem accepts_filter {s : Side} {e : Obs} (hx : s e.left = true)
    (hy : s e.right = true) (w : Word) : Accepts (w.filter s) e ↔ Accepts w e := by
  simp only [Accepts,position_filter hx hy]

section
variable {N : ℕ} {p : Prog} {H : List Obs}

theorem Seen.left_family (h : Seen N p H) (s : Side) :
    Family s true (left s (List.range N)).length ((fibre N p H).image (left s)) := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  exact ⟨fun _ hi => (List.mem_filter.mp hi).2,
    (((h.mem_fibre u).mp hu).1.filter s).length_eq⟩

theorem Seen.right_family (h : Seen N p H) (s : Side) :
    Family s false (right s (List.range N)).length ((fibre N p H).image (right s)) := by
  intro w hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
  refine ⟨fun i hi => ?_,
    (((h.mem_fibre u).mp hu).1.filter (fun i => !s i)).length_eq⟩
  simpa using (List.mem_filter.mp hi).2

/-- Splicing any two observed projections and interleaving them in any
order gives another possible input under the same comparison transcript. -/
theorem Seen.factor (h : Seen N p H) {s : Side} (sep : Internal s H) :
    fibre N p H =
      pool ((fibre N p H).image (left s)) ((fibre N p H).image (right s)) := by
  ext w
  rw [mem_pool (h.left_family s) (h.right_family s) w]
  constructor
  · intro hw
    exact ⟨mem_image_of_mem _ hw, mem_image_of_mem _ hw⟩
  · rintro ⟨hl,hr⟩
    obtain ⟨u,hu,lu⟩ := mem_image.mp hl
    obtain ⟨v,hv,rv⟩ := mem_image.mp hr
    obtain ⟨up,cu⟩ := (h.mem_fibre _).mp hu
    obtain ⟨vp,cv⟩ := (h.mem_fibre _).mp hv
    apply (h.mem_fibre w).mpr
    constructor
    · apply (List.filter_append_perm s w).symm.trans
      change (left s w ++ right s w).Perm _
      rw [← lu,← rv]
      exact ((up.filter s).append (vp.filter (fun i => !s i))).trans
        (List.filter_append_perm _ _)
    · intro e he
      cases t : s e.left with
      | true =>
        have t' := (sep e he).symm.trans t
        apply (accepts_filter t t' w).mp
        change Accepts (left s w) e
        rw [← lu]
        exact (accepts_filter t t' u).mpr (cu e he)
      | false =>
        let r := fun i => !s i
        have tr : r e.left = true := by simp [r,t]
        have tr' : r e.right = true := by simp [r,← sep e he,t]
        apply (accepts_filter tr tr' w).mp
        change Accepts (right s w) e
        rw [← rv]
        exact (accepts_filter tr tr' v).mpr (cv e he)
end


/-- A split can be verified by inspection of the prefix, or by an exact
description of the compatible orders. The latter is useful after removing
relations implied by other comparisons. -/
structure Split (N : ℕ) (p : Prog) (H : List Obs) (s : Side) (A B : Finset Word)
    (m n x y : ℕ) : Prop where
  seen : Seen N p H
  sideA : Family s true m A
  sideB : Family s false n B
  factor : fibre N p H = pool A B
  topA : Top A x
  topB : Top B y
  hx : x < N
  hy : y < N

theorem Seen.split {N p H} (h : Seen N p H) {s : Side} (sep : Internal s H)
    {x y : ℕ} (ax : Top ((fibre N p H).image (left s)) x)
    (by' : Top ((fibre N p H).image (right s)) y) (hx : x < N) (hy : y < N) :
    Split N p H s ((fibre N p H).image (left s)) ((fibre N p H).image (right s))
      (left s (List.range N)).length (right s (List.range N)).length x y :=
  ⟨h,h.left_family s,h.right_family s,h.factor sep,ax,by',hx,hy⟩

noncomputable section
open scoped Classical

def wins (N : ℕ) (p : Prog) (H : List Obs) (x y : ℕ) : Finset (Ranks N) :=
  (paths N p H).filter fun σ => value σ x ≥ value σ y

namespace Split

variable {N : ℕ} {p : Prog} {H : List Obs} {s : Side} {A B : Finset Word}
    {m n x y : ℕ}

theorem nonempty (h : Split N p H s A B m n x y) : A.Nonempty ∧ B.Nonempty := by
  obtain ⟨w,hw⟩ := h.seen.nonempty
  rw [h.factor,mem_pool h.sideA h.sideB] at hw
  exact ⟨⟨_,hw.1⟩,⟨_,hw.2⟩⟩

theorem orders (h : Split N p H s A B m n x y) :
    (wins N p H x y).image word = (pool A B).filter (takes s) := by
  ext w
  rw [wins,mem_image,mem_filter]
  constructor
  · rintro ⟨σ,hσ,rfl⟩
    obtain ⟨hs,he⟩ := mem_filter.mp hσ
    have hw : word σ ∈ pool A B := h.factor ▸ (show word σ ∈ fibre N p H from
      mem_image.mpr ⟨σ,hs,rfl⟩)
    exact ⟨hw,(head_iff h.sideA h.sideB h.topA h.topB _ hw).1.mp
      ((word_order σ h.hx h.hy).mpr he)⟩
  · rintro ⟨hw,hl⟩
    have he := (head_iff h.sideA h.sideB h.topA h.topB _ hw).1.mpr hl
    rw [← h.factor] at hw
    obtain ⟨σ,hσ,rfl⟩ := mem_image.mp hw
    exact ⟨σ,mem_filter.mpr ⟨hσ,(word_order σ h.hx h.hy).mp he⟩,rfl⟩

/-- Conditional first comparison probability, on the original sample
space and conditioned on the observed prefix. -/
theorem win_probability (h : Split N p H s A B m n x y) (hs : 0 < m+n) :
    ((wins N p H x y).card : ℝ) / (paths N p H).card = (m : ℝ) / (m+n : ℝ) := by
  rw [← card_image_of_injective (wins N p H x y) (word_injective N),h.orders,
    ← fibre_card,h.factor]
  exact pool_probability h.sideA h.sideB h.nonempty.1 h.nonempty.2 hs

/-- Uniform expectation over the interleaving and both internal orders. -/
theorem conditional_mean (h : Split N p H s A B m n x y) (f : Word → ℝ) :
    (∑ σ ∈ paths N p H, f (word σ)) / (paths N p H).card =
      (∑ u ∈ A, ∑ v ∈ B, ∑ w ∈ weaves u v, f w) /
        ((A.card * B.card * (m+n).choose m : ℕ) : ℝ) := by
  rw [conditional_word_average, h.factor,sum_pool h.sideA h.sideB,card_pool h.sideA h.sideB]

theorem win_support (h : Split N p H s A B (m+1) n x y) :
    (wins N p H x y).image word = (pool (residual A x) B).image (x :: ·) := by
  have hx := head_of_pure_top h.sideA h.topA h.nonempty.1
  rw [h.orders,← residual_left h.sideA h.sideB x hx,← residual_image]
  exact filter_congr (fun w hw => (head_iff h.sideA h.sideB h.topA h.topB w hw).2)

/-- After promotion the remaining word is uniform on the smaller pool.
The original labels and rank assignments are retained in the left sum. -/
theorem win_residual_mean (h : Split N p H s A B (m+1) n x y) (f : Word → ℝ) :
    (∑ σ ∈ wins N p H x y, f (word σ).tail) / (wins N p H x y).card =
      (∑ w ∈ pool (residual A x) B, f w) / (pool (residual A x) B).card := by
  have e := h.win_support
  let g : Word → ℝ := fun w => f w.tail
  change (∑ σ ∈ wins N p H x y, g (word σ)) / _ = _
  rw [← card_image_of_injective (wins N p H x y) (word_injective N),
    ← sum_image (f := g) (word_injective N).injOn,e,
    card_image_of_injective _ (cons_injective x),sum_image (cons_injective x).injOn]
  rfl
end Split
end


/-- A full transcript cannot be a proper prefix of another path of the
same program. The output is fixed once the transcript is known. -/
theorem full_trace {p : Prog} {u v : ℕ → ℕ} (h : trace p u <+: trace p v) :
    trace p u = trace p v ∧ p.run u = p.run v ∧ p.cost u = p.cost v := by
  induction p with
  | pure _ => exact ⟨rfl,rfl,rfl⟩
  | cmp x y a b ha hb =>
    rw [trace,trace,List.cons_prefix_cons] at h
    by_cases hu : u x ≥ u y <;> by_cases hv : v x ≥ v y
    · simp only [test,hu,hv,ite_true] at h
      obtain ⟨s,t,r⟩ := ha h.2
      simp [trace,Prog.run,Prog.cost,test,hu,hv,s,t,r]
    · simp [test,hu,hv] at h
    · simp [test,hu,hv] at h
    · simp only [test,hu,hv,ite_false] at h
      obtain ⟨s,t,r⟩ := hb h.2
      simp [trace,Prog.run,Prog.cost,test,hu,hv,s,t,r]

namespace Split
variable {N : ℕ} {p : Prog} {H : List Obs} {s : Side} {A B : Finset Word}
    {m n x y : ℕ}

theorem swap (h : Split N p H s A B m n x y) :
    Split N p H (fun i => !s i) B A n m y x := by
  have a : Family (fun i => !s i) true n B := by
    intro w hw
    exact ⟨fun i hi => by simp [(h.sideB w hw).1 i hi],(h.sideB w hw).2⟩
  have b : Family (fun i => !s i) false m A := by
    intro w hw
    exact ⟨fun i hi => by simp [(h.sideA w hw).1 i hi],(h.sideA w hw).2⟩
  refine ⟨h.seen,a,b,?_,h.topB,h.topA,h.hy,h.hx⟩
  ext w
  rw [h.factor,mem_pool h.sideA h.sideB,mem_pool a b]
  simp [left,right,and_comm]

theorem sides_pos (h : Split N p H s A B m n x y) : 0 < m ∧ 0 < n := by
  have top_pos {A : Finset Word} {m : ℕ} {v x}
      (a : Family s v m A) (t : Top A x) (ne : A.Nonempty) : 0 < m := by
    obtain ⟨w,hw⟩ := ne
    rw [← (a w hw).2]
    have hx := t w hw
    cases w <;> simp_all only [List.head?_nil,List.length_cons,Nat.zero_lt_succ,
      reduceCtorEq]
  exact ⟨top_pos h.sideA h.topA h.nonempty.1,top_pos h.sideB h.topB h.nonempty.2⟩

theorem winning_nonempty (h : Split N p H s A B (m+1) n x y) :
    (wins N p H x y).Nonempty := by
  have pos : 0 < ((wins N p H x y).card : ℝ) / (paths N p H).card := by
    rw [h.win_probability (by omega)]
    positivity
  by_contra ne
  rw [not_nonempty_iff_eq_empty.mp ne] at pos
  simp at pos

/-- Each possible pair of internal orders has exactly the same number
of realizations in the original rank sample, namely all shuffle patterns. -/
theorem projection_count (h : Split N p H s A B m n x y)
    {u v : Word} (hu : u ∈ A) (hv : v ∈ B) :
    ((paths N p H).filter (fun σ => left s (word σ) = u ∧ right s (word σ) = v)).card =
      (m+n).choose m := by
  let E := fun w : Word => left s w = u ∧ right s w = v
  have support : (fibre N p H).filter E = weaves u v := by
    ext w
    rw [h.factor,mem_filter,mem_pool h.sideA h.sideB,
      mem_weaves (h.sideA u hu).1 (h.sideB v hv).1]
    exact ⟨And.right,fun hw => ⟨⟨hw.1.symm ▸ hu,hw.2.symm ▸ hv⟩,hw⟩⟩
  apply (conditional_event_card N p H E).trans
  rw [support,card_weaves (h.sideA u hu).1 (h.sideB v hv).1,
    (h.sideA u hu).2,(h.sideB v hv).2]
end Split
end HeapBounds.Shuffle

#print axioms HeapBounds.Shuffle.full_trace
#print axioms HeapBounds.Shuffle.Seen.mem_fibre
#print axioms HeapBounds.Shuffle.Seen.factor
#print axioms HeapBounds.Shuffle.Seen.split
#print axioms HeapBounds.Shuffle.Split.projection_count
#print axioms HeapBounds.Shuffle.Split.conditional_mean
#print axioms HeapBounds.Shuffle.Split.win_probability
#print axioms HeapBounds.Shuffle.Split.winning_nonempty
#print axioms HeapBounds.Shuffle.Split.win_residual_mean
#print axioms HeapBounds.Shuffle.Split.swap

