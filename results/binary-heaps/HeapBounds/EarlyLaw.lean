import HeapBounds.Shuffle
import HeapBounds.Seven

/-!
# The two free keys at a held group of 31

A word is an actual order of labels, largest first. The first free key
is shuffled into the 29 old keys. We compute counts by deleting a known
maximum and projecting the residual order onto either component. The
second free key is unrestricted and can be projected away.

All identities count finite sets of orders. The component families may
be restricted by arbitrary internal observations. No independence or
probability assumptions appear in the counting lemmas.
-/
namespace HeapBounds.Shuffle.Early
open Finset
open scoped Classical
noncomputable section

abbrev Orders := Finset Word
def key (x : ℕ) : Side := fun i => i == x
def singletonKey (x : ℕ) : Orders := {[x]}
def addKey (x : ℕ) (A : Orders) : Orders := pool (singletonKey x) A
def plus (x : ℕ) (s : Side) : Side := fun i => key x i || s i
def opposite (s : Side) : Side := fun i => !s i
abbrev Absent (x m : ℕ) (A : Orders) := Family (key x) false m A

variable {s r : Side} {x y m n : ℕ} {A B : Orders} {v : Bool}

private theorem family_filter (a : Family s v m A) (P : Word → Prop) [DecidablePred P] :
    Family s v m (A.filter P) := fun w h => a w (mem_filter.mp h).1

private theorem size_split (s : Side) (w : Word) :
    (left s w).length + (right s w).length = w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    cases e : s i <;> simp [left,right,e] at ih ⊢ <;> omega

/-- Any label property shared by the two families is preserved by merging. -/
theorem pool_family (a : Family s true m A) (b : Family s false n B)
    (p : Family r v m A) (q : Family r v n B) : Family r v (m+n) (pool A B) := by
  intro w hw
  obtain ⟨hl,hr⟩ := (mem_pool a b w).mp hw
  constructor
  · intro i h
    cases e : s i with
    | true => exact (p _ hl).1 i (by simp [left,h,e])
    | false => exact (q _ hr).1 i (by simp [right,h,e])
  · rw [← size_split s w,(p _ hl).2,(q _ hr).2]

theorem singleton_family (x : ℕ) : Family (key x) true 1 (singletonKey x) := by
  intro w hw
  simp [singletonKey] at hw
  subst w
  simp [Pure,key]

theorem addKey_card (h : Absent x m A) : (addKey x A).card = (m+1) * A.card := by
  rw [addKey,card_pool (singleton_family x) h]
  simp [singletonKey,mul_comm,add_comm]

/-- Inserting an unconstrained key multiplies every projected count
by precisely the same number of positions. -/
theorem addKey_project (h : Absent x m A) (P : Word → Prop) [DecidablePred P] :
    (addKey x A).filter (fun w => P (right (key x) w)) = addKey x (A.filter P) := by
  ext w
  rw [mem_filter,addKey,addKey,mem_pool (singleton_family x) h,
    mem_pool (singleton_family x) (family_filter h P),mem_filter,and_assoc]

theorem addKey_project_card (h : Absent x m A) (P : Word → Prop) [DecidablePred P] :
    ((addKey x A).filter (fun w => P (right (key x) w))).card =
      (m+1) * (A.filter P).card := by
  rw [addKey_project h P,addKey_card (family_filter h P)]

theorem head_card (A : Orders) (x : ℕ) :
    (A.filter (fun w => w.head? = some x)).card = (residual A x).card := by
  rw [residual_image,card_image_of_injective _ (cons_injective x)]

theorem addKey_max (h : Absent x m A) :
    ((addKey x A).filter (fun w => w.head? = some x)).card = A.card := by
  rw [head_card,addKey,residual_left (singleton_family x) h x (by simp [key])]
  have e : residual (singletonKey x) x = {[]} := by
    ext w
    simp [mem_residual,singletonKey]
  rw [e]
  have e' : pool {[]} A = A := by
    ext w
    simp [pool,weaves]
  rw [e']

theorem addKey_residual (h : Absent x (m+1) A) (ne : y ≠ x) :
    residual (addKey x A) y = addKey x (residual A y) :=
  residual_right (singleton_family x) h y (by simp [key,ne])


theorem project_left (a : Family s true m A) (b : Family s false n B)
    (P : Word → Prop) [DecidablePred P] :
    (pool A B).filter (fun w => P (left s w)) = pool (A.filter P) B := by
  ext w
  rw [mem_filter,mem_pool a b,mem_pool (family_filter a P) b,mem_filter]
  tauto

theorem project_left_card (a : Family s true m A) (b : Family s false n B)
    (P : Word → Prop) [DecidablePred P] :
    ((pool A B).filter (fun w => P (left s w))).card =
      (A.filter P).card * B.card * (m+n).choose m := by
  rw [project_left a b P,card_pool (family_filter a P) b]

theorem plus_family (a : Family s v m A) (p : Absent x m A) :
    Family (plus x s) v m A := by
  intro w hw
  refine ⟨?_,(a _ hw).2⟩
  intro i hi
  simp [plus,(p _ hw).1 i hi,(a _ hw).1 i hi]

theorem addKey_family (a : Family s true m A) (p : Absent x m A) :
    Family (plus x s) true (1+m) (addKey x A) := by
  refine pool_family (singleton_family x) p ?_ (plus_family a p)
  intro w hw
  have f := singleton_family x w hw
  exact ⟨fun i hi => by simp [plus,f.1 i hi], f.2⟩

/-- Insert into the whole shuffle, or first into the selected component
and then shuffle. This identity is on sets of actual label orders. -/
theorem addKey_assoc (a : Family s true m A) (b : Family s false n B)
    (p : Absent x m A) (q : Absent x n B) :
    addKey x (pool A B) = pool (addKey x A) B := by
  ext w
  rw [mem_pool (addKey_family a p) (plus_family b q),addKey,addKey,
    mem_pool (singleton_family x) (pool_family a b p q),mem_pool a b,
    mem_pool (singleton_family x) p,and_assoc]
  have f : (fun i => key x i && plus x s i) = key x := by
    funext i; cases h : key x i <;> simp [plus,h]
  have g : (fun i => (!key x i) && plus x s i) = fun i => s i && !key x i := by
    funext i; cases h : key x i <;> simp [plus,h]
  have j : (fun i => !plus x s i) = fun i => (!s i) && !key x i := by
    funext i; cases h : key x i <;> simp [plus,h]
  simp only [left,right,List.filter_filter,f,g,j]

theorem opposite_family (a : Family s v m A) : Family (opposite s) (!v) m A := by
  intro w hw
  exact ⟨fun i hi => by simp [opposite,(a _ hw).1 i hi],(a _ hw).2⟩

theorem pool_flip (a : Family s true m A) (b : Family s false n B) :
    pool A B = pool B A := by
  have b' : Family (opposite s) true n B := opposite_family b
  have a' : Family (opposite s) false m A := opposite_family a
  ext w
  rw [mem_pool a b,mem_pool b' a']
  unfold opposite
  simp [left,right,and_comm]

/-- The key x precedes the entire selected family. -/
abbrev beats (x : ℕ) (s : Side) (w : Word) : Prop :=
  (left (plus x s) w).head? = some x

theorem beats_card (a : Family s true m A) (b : Family s false n B)
    (p : Absent x m A) (q : Absent x n B) :
    (m+1) * ((addKey x (pool A B)).filter (beats x s)).card = (addKey x (pool A B)).card := by
  rw [addKey_assoc a b p q]
  unfold beats
  rw [project_left_card (addKey_family a p) (plus_family b q) (fun w => w.head? = some x),
    card_pool (addKey_family a p) (plus_family b q),addKey_max p,addKey_card p]
  simp only [mul_assoc]


/-- In the order after removing t, x precedes the six, but is not the
maximum. Any key ahead of x belongs to the other seven. This is
exactly the case that saves the comparison against t. -/
abbrev saving (x : ℕ) (r : Side) (w : Word) : Prop :=
  beats x r w ∧ ¬w.head? = some x

/-- With b the known maximum of the other seven, the second condition
of the event says exactly that b precedes x. -/
theorem saving_iff (a : Family r true 6 A) (b : Family r false 7 B)
    (p : Absent x 6 A) (q : Absent x 7 B) {y : ℕ} (top : Top B y)
    (w : Word) (hw : w ∈ addKey x (pool A B)) :
    saving x r w ↔ beats x r w ∧ w.idxOf y < w.idxOf x := by
  rw [addKey_assoc a b p q] at hw
  have a' := addKey_family a p
  have b' := plus_family b q
  have ht : Top ((addKey x A).filter (fun z => z.head? = some x)) x :=
    fun _ h => (mem_filter.mp h).2
  apply and_congr_right
  intro pre
  have hw' : w ∈ pool ((addKey x A).filter (fun z => z.head? = some x)) B := by
    rw [← project_left a' b']
    exact mem_filter.mpr ⟨hw,pre⟩
  obtain ⟨e,f⟩ := head_iff (family_filter a' _) b' ht top w hw'
  rw [← not_le,e,f]

theorem saving_card (a : Family r true 6 A) (b : Family r false 7 B)
    (p : Absent x 6 A) (q : Absent x 7 B) :
    14 * ((addKey x (pool A B)).filter (saving x r)).card = (addKey x (pool A B)).card := by
  let F := addKey x (pool A B)
  have he : (F.filter (beats x r)).filter (fun w => w.head? = some x) =
      F.filter (fun w => w.head? = some x) := by
    ext w
    simp only [mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hw,hx⟩
      refine ⟨⟨hw,?_⟩,hx⟩
      cases w with
      | nil => simp at hx
      | cons i w =>
        simp at hx
        subst i
        simp [beats,left,plus,key]
  have eq := card_filter_add_card_filter_not (s := F.filter (beats x r))
    (fun w => w.head? = some x)
  rw [he,filter_filter] at eq
  have above := addKey_max (pool_family a b p q)
  have all := addKey_card (pool_family a b p q)
  have six := beats_card a b p q
  unfold F at eq
  unfold saving
  omega

/-- Exact identification of the two integers counted by the small rank
program. Both counts are multiplied by the number of allowed internal
orders of the two components. -/
theorem rankCount (a : Family r true 6 A) (b : Family r false 7 B)
    (p : Absent x 6 A) (q : Absent x 7 B) :
    ((addKey x (pool A B)).filter (saving x r)).card =
      A.card * B.card * Seven.Early.gains ∧
    (addKey x (pool A B)).card = A.card * B.card * Seven.Early.possibilities := by
  have z := saving_card a b p q
  have c := addKey_card (pool_family a b p q)
  rw [card_pool a b,show Nat.choose (6+7) 6 = 1716 by decide] at c
  rw [Seven.Early.rankCount.1,Seven.Early.rankCount.2.1]
  omega

theorem chosen_count (a : Family s true m A) (b : Family s false n B)
    (u : Top A x) (v : Top B y) :
    (m+n) * ((pool A B).filter (fun w => w.head? = some x)).card = (pool A B).card * m := by
  have e : (pool A B).filter (fun w => w.head? = some x) = (pool A B).filter (takes s) := by
    apply filter_congr
    exact fun w hw => (head_iff a b u v w hw).2.symm
  rw [e,card_pool_left a b]

theorem residual_filter (F : Orders) (z : ℕ) (P : Word → Prop) [DecidablePred P] :
    ((F.filter (fun w => w.head? = some z)).filter (fun w => P w.tail)).card =
      ((residual F z).filter P).card := by
  rw [residual_image,filter_image,card_image_of_injective _ (cons_injective z)]
  rfl


/-- Before inserting x, z is the largest old key. -/
def branch (x z : ℕ) (F : Orders) := F.filter (fun w => (right (key x) w).head? = some z)

/-- The old winner is still the largest after insertion. -/
def below (z : ℕ) (F : Orders) := F.filter (fun w => w.head? = some z)

/-- The free key is largest and z is the old maximum. -/
def above (x z : ℕ) (F : Orders) := below x (branch x z F)

theorem below_eq (ne : y ≠ x) (F : Orders) :
    below y F = (branch x y F).filter (fun w => ¬ w.head? = some x) := by
  ext w
  simp only [below,branch,mem_filter]
  cases w with
  | nil => simp [right]
  | cons i w =>
    by_cases h : i = x
    · simp [h,Ne.symm ne]
    · simp [right,key,h]

theorem branch_card (h : Absent x m A) (z : ℕ) :
    (branch x z (addKey x A)).card = (m+1) * (below z A).card :=
  addKey_project_card h (fun w => w.head? = some z)

theorem above_card (h : Absent x m A) (z : ℕ) :
    (above x z (addKey x A)).card = (below z A).card := by
  unfold above branch below
  rw [addKey_project h (fun w => w.head? = some z),addKey_max (family_filter h _)]

theorem below_card (h : Absent x (m+1) A) (ne : y ≠ x) :
    (below y (addKey x A)).card = (m+1) * (below y A).card := by
  unfold below
  rw [head_card,addKey_residual h ne,addKey_card (family_residual h y),head_card]

/-- The two cases on any old winner exhaust the branch. -/
theorem branch_partition (h : Absent x (m+1) A) (ne : y ≠ x) :
    (below y (addKey x A)).card + (above x y (addKey x A)).card =
      (branch x y (addKey x A)).card := by
  rw [below_card h ne,above_card h,branch_card h,Nat.succ_mul (m+1)]

/-- A held pair and its partner. Sides s and r indicate the held
fourteen and the six under the winner of its internal comparison.
T and U may be restricted by any internal observations consistent
with the indicated free interleavings. -/
structure Held where
  x : ℕ
  t : ℕ
  u : ℕ
  s : Side
  r : Side
  T : Orders
  U : Orders
  six : Orders
  seven : Orders
  held : Family s true 14 T
  partner : Family s false 15 U
  topT : Top T t
  topU : Top U u
  existsT : T.Nonempty
  existsU : U.Nonempty
  freshT : Absent x 14 T
  freshU : Absent x 15 U
  first : Family r true 6 six
  second : Family r false 7 seven
  rest : residual T t = pool six seven

namespace Held

variable (H : Held)

def old := pool H.T H.U
def full := addKey H.x H.old
def V := residual H.U H.u

theorem absent : Absent H.x 29 H.old := pool_family H.held H.partner H.freshT H.freshU

theorem ne_t : H.t ≠ H.x := by
  have e := head_of_pure_top H.freshT H.topT H.existsT
  simpa [key] using e

theorem ne_u : H.u ≠ H.x := by
  have e := head_of_pure_top H.freshU H.topU H.existsU
  simpa [key] using e

theorem branch_iff (w : Word) (hw : w ∈ H.full) :
    w ∈ branch H.x H.t H.full ↔ w.idxOf H.t ≤ w.idxOf H.u := by
  have f := ((mem_pool (singleton_family H.x) H.absent w).mp hw).2
  obtain ⟨e,g⟩ := head_iff H.held H.partner H.topT H.topU _ f
  have t : (!key H.x H.t) = true := by simp [key,H.ne_t]
  have u : (!key H.x H.u) = true := by simp [key,H.ne_u]
  rw [branch,mem_filter,and_iff_right hw,← g,← e]
  exact position_filter (s := fun i => !key H.x i) t u w

theorem first_t :
    29 * (branch H.x H.t H.full).card = 14 * H.full.card := by
  have c := chosen_count H.held H.partner H.topT H.topU
  unfold full
  rw [branch_card H.absent,addKey_card H.absent]
  unfold below old
  omega

theorem first_u :
    29 * (branch H.x H.u H.full).card = 15 * H.full.card := by
  have a : Family (opposite H.s) true 15 H.U := opposite_family H.partner
  have b : Family (opposite H.s) false 14 H.T := opposite_family H.held
  have c := chosen_count a b H.topU H.topT
  rw [← pool_flip H.held H.partner] at c
  unfold full
  rw [branch_card H.absent,addKey_card H.absent]
  unfold below old
  omega

theorem held_cases :
    30 * (below H.t H.full).card = 29 * (branch H.x H.t H.full).card ∧
    30 * (above H.x H.t H.full).card = (branch H.x H.t H.full).card := by
  unfold full
  rw [below_card H.absent H.ne_t,above_card H.absent,branch_card H.absent]
  omega


theorem nonempty : H.full.Nonempty := by
  rw [← card_pos,full,addKey_card H.absent,old,card_pool H.held H.partner]
  exact Nat.mul_pos (by decide) (Nat.mul_pos
    (Nat.mul_pos (card_pos.mpr H.existsT) (card_pos.mpr H.existsU))
    (Nat.choose_pos (Nat.le_add_right _ _)))

/-- Actual support below t, with the old maximum removed. -/
theorem after_t : residual H.full H.t = addKey H.x (pool (pool H.six H.seven) H.U) := by
  have et := head_of_pure_top H.held H.topT H.existsT
  rw [full,addKey_residual H.absent H.ne_t,old,
    residual_left H.held H.partner H.t et,H.rest]

/-- Actual support below u. The two fourteens are freely interleaved. -/
theorem after_u : residual H.full H.u = addKey H.x (pool H.T H.V) := by
  have eu := head_of_pure_top H.partner H.topU H.existsU
  rw [full,addKey_residual H.absent H.ne_u,old,
    residual_right H.held H.partner H.u eu,V]

private theorem rest_nonempty : (pool H.six H.seven).Nonempty := by
  obtain ⟨w,hw⟩ := H.existsT
  have ht := H.topT w hw
  rw [← H.rest]
  exact ⟨w.tail,mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,ht⟩,rfl⟩⟩

private theorem append_mem_weaves (a b : Word) : a ++ b ∈ weaves a b := by
  induction a with
  | nil => simp [weaves]
  | cons i a ih =>
    cases b with
    | nil => simp [weaves]
    | cons j b =>
      rw [weaves]
      exact mem_union.mpr (Or.inl (mem_image.mpr ⟨_,ih,rfl⟩))

private theorem pieces : Absent H.x 6 H.six ∧ Absent H.x 7 H.seven := by
  obtain ⟨w,hw⟩ := H.rest_nonempty
  obtain ⟨ha,hb⟩ := (mem_pool H.first H.second w).mp hw
  have h := family_residual H.freshT H.t
  rw [H.rest] at h
  have join (a b : Word) (ra : a ∈ H.six) (rb : b ∈ H.seven) :
      Pure (key H.x) false (a ++ b) :=
    (h _ (mem_biUnion.mpr ⟨(a,b),mem_product.mpr ⟨ra,rb⟩,append_mem_weaves a b⟩)).1
  constructor
  · intro v hv
    exact ⟨fun i hi => join v _ hv hb i (List.mem_append_left _ hi),(H.first _ hv).2⟩
  · intro v hv
    exact ⟨fun i hi => join _ v ha hv i (List.mem_append_right _ hi),(H.second _ hv).2⟩

/-- Orders in which the changed comparison saves a test. The projection
only discards the partner. It retains the actual free key and both
parts of the held group. -/
def saved : Orders :=
  (below H.t H.full).filter fun w => saving H.x H.r (left (plus H.x H.s) w.tail)

/-- The savings event has exactly one fourteenth of the mass below t. -/
theorem saved_count : 14 * H.saved.card = (below H.t H.full).card := by
  have a := family_residual H.held H.t
  have p := family_residual H.freshT H.t
  rw [H.rest] at a p
  have a' := addKey_family a p
  have b' := plus_family H.partner H.freshU
  unfold saved below
  rw [residual_filter H.full H.t (fun w => saving H.x H.r (left (plus H.x H.s) w)),
    head_card, H.after_t,addKey_assoc a H.partner p H.freshU,
    project_left_card a' b' (saving H.x H.r),card_pool a' b']
  rw [← mul_assoc,← mul_assoc,saving_card H.first H.second H.pieces.1 H.pieces.2]

/-- Gains are counted on the full thirty-key orders, charging one
extra comparison on the orders with x above the winning t. -/
theorem gain_per_pair :
    58 * H.saved.card = H.full.card + 58 * (above H.x H.t H.full).card := by
  have h₁ := H.first_t
  have h₂ := H.held_cases
  have h₃ := H.saved_count
  omega


end Held

def inputs (x : ℕ) (s : Side) (w : Word) : Word × Word :=
  let z := right (key x) w
  (left s z,right s z)

/-- Selection can be any function of the two internal orders. It
cannot examine how the orders or the free key were interleaved. -/
abbrev passes (x : ℕ) (s : Side) (choose : Word × Word → Bool) (w : Word) : Prop :=
  beats x (if choose (inputs x s w) then s else opposite s) w

private theorem family_single {u : Word} (a : Family s v m A) (hu : u ∈ A) :
    Family s v m {u} := by
  intro w hw
  rw [mem_singleton] at hw
  exact hw.symm ▸ a u hu

/-- Conditional on both actual internal orders, exactly one of m+1
relative positions of x is above the selected group. -/
theorem adaptive_count (a : Family s true m A) (b : Family s false m B)
    (p : Absent x m A) (q : Absent x m B) (choose : Word × Word → Bool) :
    (m+1) * ((addKey x (pool A B)).filter (passes x s choose)).card =
      (addKey x (pool A B)).card := by
  let F := addKey x (pool A B)
  let T := A ×ˢ B
  let part (z : Word × Word) := addKey x (pool {z.1} {z.2})
  have mem (z : Word × Word) (hz : z ∈ T) (w : Word) :
      w ∈ part z ↔ w ∈ F ∧ inputs x s w = z := by
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    have f := family_single a ha
    have g := family_single b hb
    have c := pool_family f g (family_single p ha) (family_single q hb)
    unfold part F addKey
    rw [mem_pool (singleton_family x) c,mem_pool (singleton_family x) (pool_family a b p q),
      mem_pool f g,mem_pool a b,mem_singleton,mem_singleton]
    simp only [inputs,Prod.ext_iff]
    constructor
    · rintro ⟨h,l,r⟩
      exact ⟨⟨h,l.symm ▸ ha,r.symm ▸ hb⟩,l,r⟩
    · exact fun h => ⟨h.1.1,h.2⟩
  have split : F = T.biUnion part := by
    ext w
    rw [mem_biUnion]
    constructor
    · intro hw
      have e := ((mem_pool (singleton_family x) (pool_family a b p q) w).mp hw).2
      have hz : inputs x s w ∈ T := mem_product.mpr ((mem_pool a b _).mp e)
      exact ⟨_,hz,(mem _ hz w).mpr ⟨hw,rfl⟩⟩
    · rintro ⟨z,hz,hw⟩
      exact ((mem z hz w).mp hw).1
  have dis : (↑T : Set (Word × Word)).PairwiseDisjoint part := by
    intro z hz z' hz' ne
    rw [Function.onFun,disjoint_left]
    intro w hw hw'
    exact ne (((mem z hz w).mp hw).2.symm.trans ((mem z' hz' w).mp hw').2)
  have dis' : (↑T : Set (Word × Word)).PairwiseDisjoint
      (fun z => (part z).filter (passes x s choose)) :=
    fun _ hz _ hz' ne => Disjoint.mono (filter_subset _ _) (filter_subset _ _) (dis hz hz' ne)
  change (m+1) * (F.filter _).card = F.card
  rw [split,filter_biUnion,card_biUnion dis',card_biUnion dis,mul_sum]
  apply sum_congr rfl
  intro z hz
  have e : (part z).filter (passes x s choose) =
      (part z).filter (beats x (if choose z then s else opposite s)) := by
    apply filter_congr
    intro w hw
    unfold passes
    rw [((mem z hz w).mp hw).2]
  rw [e]
  obtain ⟨ha,hb⟩ := mem_product.mp hz
  have f := family_single a ha
  have g := family_single b hb
  split
  · exact beats_card f g (family_single p ha) (family_single q hb)
  · unfold part
    rw [pool_flip f g]
    exact beats_card (opposite_family g) (opposite_family f)
      (family_single q hb) (family_single p ha)


namespace Held
variable (H : Held)

/-- If u is still on top, x beats the chosen fourteen precisely on
the middle event. A true choice selects T, a false choice selects V. -/
def middle (choose : Word × Word → Bool) : Orders :=
  (below H.u H.full).filter fun w => passes H.x H.s choose w.tail

def lower (choose : Word × Word → Bool) : Orders :=
  (below H.u H.full).filter fun w => ¬passes H.x H.s choose w.tail

theorem middle_count (choose : Word × Word → Bool) :
    15 * (H.middle choose).card = (below H.u H.full).card := by
  unfold middle below
  rw [residual_filter H.full H.u (passes H.x H.s choose),head_card,H.after_u]
  exact adaptive_count H.held (family_residual H.partner H.u) H.freshT
    (family_residual H.freshU H.u) choose

/-- Unconditional masses of x below p, between p and u, and above u.
In particular the result tolerates arbitrary data-dependent choices
based only on the internal orders. -/
theorem partner_masses (choose : Word × Word → Bool) :
    30 * (H.lower choose).card = 14 * H.full.card ∧
    30 * (H.middle choose).card = H.full.card ∧
    (29 * 30) * (above H.x H.u H.full).card = 15 * H.full.card := by
  have h₁ := H.first_u
  have h₂ := H.middle_count choose
  have h₃ : (H.middle choose).card + (H.lower choose).card = (below H.u H.full).card :=
    card_filter_add_card_filter_not (s := below H.u H.full) (fun w : Word => passes H.x H.s choose w.tail)
  have h₄ : 30 * (above H.x H.u H.full).card = (branch H.x H.u H.full).card := by
    unfold full
    rw [above_card H.absent,branch_card H.absent]
  have h₅ := branch_partition H.absent H.ne_u
  change (below H.u H.full).card + (above H.x H.u H.full).card =
    (branch H.x H.u H.full).card at h₅
  omega

/-- The exact numerical gain, taking a difference in the reals so that
the additional comparison when x wins is charged with its sign. -/
theorem net_gain :
    ((H.saved.card : ℝ) - (above H.x H.t H.full).card) / H.full.card = 1 / 58 := by
  have hp : 0 < (H.full.card : ℝ) := by exact_mod_cast card_pos.mpr H.nonempty
  have h : 58 * (H.saved.card : ℝ) =
      H.full.card + 58 * (above H.x H.t H.full).card := by exact_mod_cast H.gain_per_pair
  apply (div_eq_div_iff hp.ne' (by norm_num : (58 : ℝ) ≠ 0)).mpr
  linarith

/-- Every projected event has the same probability after adding the
second free key y. Thus all preceding identities hold on the full
thirty-one-key orders as well. -/
theorem final_key {y : ℕ} (hy : y ≠ H.x)
    (yt : Absent y 14 H.T) (yu : Absent y 15 H.U)
    (P : Word → Prop) [DecidablePred P] :
    ((addKey y H.full).filter (fun w => P (right (key y) w))).card =
      31 * (H.full.filter P).card ∧
    (addKey y H.full).card = 31 * H.full.card := by
  have e : Absent y 1 (singletonKey H.x) := by
    intro w hw
    simp [singletonKey] at hw
    subst w
    simp [Pure,key,Ne.symm hy]
  have f : Absent y 30 H.full := pool_family (singleton_family H.x) H.absent e
    (pool_family H.held H.partner yt yu)
  exact ⟨addKey_project_card f P,addKey_card f⟩


/-- Multiplicities for rank permutations that realize a fixed program
trace prefix. Only the support equality is needed for this transfer. -/
theorem rank_multiplicity {y : ℕ} (hy : y ≠ H.x)
    (yt : Absent y 14 H.T) (yu : Absent y 15 H.U)
    (p : Prog) (tr : List Obs) (support : fibre 31 p tr = addKey y H.full)
    (E : Orders) (sub : E ⊆ H.full) :
    ((paths 31 p tr).filter (fun σ => right (key y) (word σ) ∈ E)).card = 31 * E.card := by
  have eq : H.full.filter (fun w => w ∈ E) = E := by
    ext w
    rw [mem_filter]
    exact ⟨And.right,fun e => ⟨sub e,e⟩⟩
  rw [conditional_event_card 31 p tr (fun w => right (key y) w ∈ E),support,
    (H.final_key hy yt yu (fun w => w ∈ E)).1,eq]

/-- Exact signed mean for the comparison change on the original rank
assignments, after putting y back. This applies to any trace prefix
whose conditional support is the indicated held shuffle. -/
theorem rank_gain {y : ℕ} (hy : y ≠ H.x)
    (yt : Absent y 14 H.T) (yu : Absent y 15 H.U)
    (p : Prog) (tr : List Obs) (support : fibre 31 p tr = addKey y H.full) :
    (∑ σ ∈ paths 31 p tr,
      ((if right (key y) (word σ) ∈ H.saved then (1 : ℝ) else 0) -
       (if right (key y) (word σ) ∈ above H.x H.t H.full then (1 : ℝ) else 0))) /
        (paths 31 p tr).card = 1/58 := by
  have sg : H.saved ⊆ H.full := (filter_subset _ _).trans (filter_subset _ _)
  have sl : above H.x H.t H.full ⊆ H.full := (filter_subset _ _).trans (filter_subset _ _)
  have total : (paths 31 p tr).card = 31 * H.full.card := by
    rw [← fibre_card, support]
    exact (H.final_key hy yt yu (fun _ => True)).2
  rw [sum_sub_distrib,sum_boole,sum_boole,H.rank_multiplicity hy yt yu p tr support _ sg,
    H.rank_multiplicity hy yt yu p tr support _ sl,total]
  push_cast
  rw [← mul_sub,mul_div_mul_left _ _ (by norm_num : (31 : ℝ) ≠ 0)]
  exact H.net_gain

end Held
end
end HeapBounds.Shuffle.Early


#print axioms HeapBounds.Shuffle.Early.rankCount
#print axioms HeapBounds.Shuffle.Early.Held.held_cases
#print axioms HeapBounds.Shuffle.Early.Held.partner_masses
#print axioms HeapBounds.Shuffle.Early.Held.net_gain
#print axioms HeapBounds.Shuffle.Early.Held.rank_gain
