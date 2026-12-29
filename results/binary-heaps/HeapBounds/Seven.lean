import Std

/-!
The first three ordinary, vacant merges in the binary heap builder.
The only inputs counted here are permutations of the seven ranks 0,...,6.
We prove first that our enumeration takes each ordering exactly once.
-/

namespace HeapBounds.Seven

/-- All positions for a new element, starting with the first. -/
def slots (x : Nat) : List Nat → List (List Nat)
  | [] => [[x]]
  | a :: as => (x :: a :: as) :: (slots x as).map (a :: ·)

theorem slots_perm {x : Nat} {s w : List Nat} (h : w ∈ slots x s) :
    w.Perm (x :: s) := by
  induction s generalizing w with
  | nil =>
    simp [slots] at h
    exact h ▸ .rfl
  | cons a s ih =>
    rw [slots, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨u,hu,rfl⟩
    · exact .rfl
    · exact ((ih hu).cons a).trans (.swap x a s)

theorem slots_erase {x : Nat} {s w : List Nat} (h : w ∈ slots x s) (hx : x ∉ s) :
    w.erase x = s := by
  induction s generalizing w with
  | nil => simp [slots] at h; simp [h]
  | cons a s ih =>
    rw [slots, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨u,hu,rfl⟩
    · exact List.erase_cons_head _ _
    · have ne : a ≠ x := fun e => hx (by simp [e])
      have nx : x ∉ s := fun e => hx (by simp [e])
      rw [List.erase_cons_tail (by simpa using ne), ih hu nx]

theorem slots_cover {x : Nat} {w : List Nat} (hx : x ∈ w) :
    w ∈ slots x (w.erase x) := by
  induction w with
  | nil => simp at hx
  | cons a w ih =>
    by_cases h : a = x
    · subst a
      rw [List.erase_cons_head]
      cases w <;> simp [slots]
    · rw [List.erase_cons_tail (by simpa using h), slots, List.mem_cons, List.mem_map]
      exact Or.inr ⟨w,ih ((List.mem_cons.mp hx).resolve_left (Ne.symm h)),rfl⟩

theorem slots_nodup {x : Nat} {s : List Nat} (hx : x ∉ s) : (slots x s).Nodup := by
  induction s with
  | nil => simp [slots]
  | cons a s ih =>
    have ne : a ≠ x := fun e => hx (by simp [e])
    have nx : x ∉ s := fun e => hx (by simp [e])
    rw [slots, List.nodup_cons, List.mem_map]
    refine ⟨?_,List.Pairwise.map (a :: ·) ?_ (ih nx)⟩
    · rintro ⟨_,_,eq⟩
      exact ne (List.cons.inj eq).1
    · intro _ _ hu eq
      exact hu (List.cons.inj eq).2

/-- Recursive insertion in all positions. -/
def orders : List Nat → List (List Nat)
  | [] => [[]]
  | a :: s => (orders s).flatMap (slots a)

theorem mem_orders {s w : List Nat} : w ∈ orders s ↔ w.Perm s := by
  induction s generalizing w with
  | nil => simp [orders]
  | cons a s ih =>
    rw [orders, List.mem_flatMap]
    constructor
    · rintro ⟨u,hu,h⟩
      exact (slots_perm h).trans ((ih.mp hu).cons a)
    · intro h
      have hm : a ∈ w := h.mem_iff.mpr (by simp)
      have he := h.erase a
      rw [List.erase_cons_head] at he
      exact ⟨_, ih.mpr he, slots_cover hm⟩

theorem orders_nodup {s : List Nat} (hs : s.Nodup) : (orders s).Nodup := by
  induction s with
  | nil => simp [orders]
  | cons a s ih =>
    obtain ⟨na,ds⟩ := List.nodup_cons.mp hs
    have nx (u : List Nat) (h : u ∈ orders s) : a ∉ u :=
      fun hin => na ((mem_orders.mp h).mem_iff.mp hin)
    rw [orders,List.Nodup,List.pairwise_flatMap]
    refine ⟨fun u h => slots_nodup (nx u h), ?_⟩
    -- Restrict to pairs in the given list before using disjointness.
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt x hx y hy eq
    subst y
    have ine := List.pairwise_iff_getElem.mp (ih ds) i j hi hj lt
    exact ine ((slots_erase hx (nx _ (List.getElem_mem hi))).symm.trans
      (slots_erase hy (nx _ (List.getElem_mem hj))))

def ranks := [6,5,4,3,2,1,0]
def inputs := orders ranks

theorem inputs_once : inputs.Nodup := orders_nodup (s := ranks) (by decide)

theorem inputs_exact (w : List Nat) : w ∈ inputs ↔ w.Perm (List.range 7) := by
  have h : ranks.Perm (List.range 7) := List.reverse_perm (List.range 7)
  exact (mem_orders (s := ranks)).trans ⟨fun g => g.trans h, fun g => g.trans h.symm⟩

/-- The larger leaf is put first exactly when the leaf comparison is
remembered. Swapping the two leaves changes no subsequent MR costs. -/
structure Triple where
  root : Nat
  first : Nat
  other : Nat
  known : Bool

/-- Vacant merge of three keys. It costs two comparisons. -/
def triple (x l r : Nat) : Triple :=
  let leftWon := decide (l > r)
  let hi := if leftWon then l else r
  let lo := if leftWon then r else l
  if x > hi then ⟨x,hi,lo,true⟩ else ⟨hi,x,lo,false⟩

/-- The two branches are stored with the branch followed by MR first.
The root mark says whether this branch still has the larger root by a
recorded comparison. -/
structure Block where
  root : Nat
  first : Triple
  other : Triple
  known : Bool
  comparisons : Nat

/-- The two child merges cost four tests, the choice of larger child one,
and the test of x against the larger leaf one. One extra comparison
is needed to expose the leaf direction when unknown. A separate test
against the child root is needed precisely if x beats the larger leaf. -/
def descend (x : Nat) (w b : Triple) : Block :=
  let fromLeft := w.known || decide (w.first > w.other)
  let hi := if fromLeft then w.first else w.other
  let lo := if fromLeft then w.other else w.first
  let c := 6 + (!w.known).toNat
  if x > hi then
    if x > w.root then ⟨x,⟨w.root,hi,lo,true⟩,b,true,c+1⟩
    else ⟨w.root,⟨x,hi,lo,true⟩,b,false,c+1⟩
  else ⟨w.root,⟨hi,x,lo,false⟩,b,false,c⟩

def build : List Nat → Block
  | [x,l,r,a,b,c,d] =>
    let u := triple l a b
    let v := triple r c d
    if u.root > v.root then descend x u v else descend x v u
  | _ => ⟨0,⟨0,0,0,false⟩,⟨0,0,0,false⟩,false,0⟩

/-- Codes Ddu, Ddd, Uuu, Uud, Udd in order. -/
def kind (t : Block) :=
  if t.known then t.other.known.toNat
  else 2 + t.first.known.toNat + t.other.known.toNat

def Triple.keys (v : Triple) := [v.root, v.first, v.other]

def Triple.valid (v : Triple) : Prop :=
  v.root > v.first ∧ v.root > v.other ∧ (v.known → v.first > v.other)

def Block.keys (t : Block) := t.root :: (t.first.keys ++ t.other.keys)

def Block.valid (t : Block) : Prop :=
  t.root > t.first.root ∧ t.root > t.other.root ∧
  t.first.valid ∧ t.other.valid ∧
  (t.known → t.first.root > t.other.root ∧ t.first.known)

/-- A triple is a heap and its positive mark is honest. -/
theorem triple_valid (x l r : Nat) (h : [x,l,r].Nodup) : (triple x l r).valid := by
  simp [List.nodup_cons] at h
  simp only [triple, decide_eq_true_eq]
  split <;> split <;> simp [Triple.valid] <;> grind

theorem triple_perm (x l r : Nat) : (triple x l r).keys.Perm [x,l,r] := by
  simp only [triple, decide_eq_true_eq]
  split <;> split <;>
    rw [List.perm_iff_count] <;> intro a <;>
    simp only [Triple.keys,List.count_cons,List.count_nil] <;> ac_rfl

theorem descend_valid (x : Nat) (w b : Triple)
    (hw : w.valid) (hb : b.valid) (h : w.root > b.root)
    (hwne : w.first ≠ w.other) (hx : x ∉ w.keys) : (descend x w b).valid := by
  simp [Triple.keys] at hx
  unfold Triple.valid at hw hb
  unfold descend
  split <;> simp only <;> split
  all_goals try split
  all_goals simp [Block.valid, Triple.valid] <;> grind

theorem descend_perm (x : Nat) (w b : Triple) :
    (descend x w b).keys.Perm (x :: (w.keys ++ b.keys)) := by
  unfold descend
  split <;> simp only <;> split
  all_goals try split
  all_goals
    rw [List.perm_iff_count]
    intro a
    simp only [Block.keys, Triple.keys,List.cons_append,List.nil_append,List.count_cons,List.count_nil]
    try ac_rfl

/-- The output lists keys in preorder, with MR's chosen child first.
This statement applies to arbitrary distinct natural keys. -/
theorem build_sound (x l r a b c d : Nat) (h : [x,l,r,a,b,c,d].Nodup) :
    (build [x,l,r,a,b,c,d]).valid ∧
    (build [x,l,r,a,b,c,d]).keys.Perm [x,l,r,a,b,c,d] := by
  let u := triple l a b
  let v := triple r c d
  have puv : (u.keys ++ v.keys).Perm [l,r,a,b,c,d] :=
    ((triple_perm l a b).append (triple_perm r c d)).trans
      (.cons l (List.perm_middle (l₁ := [a,b]) (l₂ := [c,d]) (a := r)))
  have hn := (puv.cons x).symm.nodup h
  have hu : u.valid := triple_valid l a b (by simp at h ⊢; grind)
  have hv : v.valid := triple_valid r c d (by simp at h ⊢; grind)
  have hx := List.nodup_cons.mp hn
  obtain ⟨du,dv,ne⟩ := List.nodup_append.mp hx.2
  have nroot := ne u.root (by simp [Triple.keys]) v.root (by simp [Triple.keys])
  simp [Triple.keys] at du dv
  rw [build]
  change (if u.root > v.root then descend x u v else descend x v u).valid ∧
    (if u.root > v.root then descend x u v else descend x v u).keys.Perm _
  split
  · exact ⟨descend_valid x u v hu hv (by omega) du.2 (fun q => hx.1 (List.mem_append_left _ q)),
      (descend_perm x u v).trans (puv.cons x)⟩
  · exact ⟨descend_valid x v u hv hu (by omega) dv.2 (fun q => hx.1 (List.mem_append_right _ q)),
      (descend_perm x v u).trans ((List.perm_append_comm.trans puv).cons x)⟩

theorem inputs_sound (w : List Nat) (h : w ∈ inputs) :
    (build w).valid ∧ (build w).keys.Perm w := by
  have p := (inputs_exact w).mp h
  have len : w.length = 7 := p.length_eq
  have nd := p.symm.nodup List.nodup_range
  clear p h
  iterate 7
    cases w
    · simp at len
    rename_i x w
  have he : w = [] := by simp at len; exact len
  subst w
  exact build_sound _ _ _ _ _ _ _ nd

def frequency (i : Nat) := inputs.countP (fun w => kind (build w) == i)
def totalCost := (inputs.map (fun w => (build w).comparisons)).sum

set_option maxHeartbeats 5000000
set_option maxRecDepth 16000

theorem exactLaw :
    inputs.length = 5040 ∧
    [frequency 0, frequency 1, frequency 2, frequency 3, frequency 4] =
      [480,240,1920,1920,480] ∧
    totalCost = 35760 := by decide +kernel

theorem normalizedLaw :
    [frequency 0, frequency 1, frequency 2, frequency 3, frequency 4].map (21 * ·) =
      [2,1,8,8,2].map (inputs.length * ·) ∧
    21 * totalCost = inputs.length * 149 := by
  rw [exactLaw.1,exactLaw.2.1,exactLaw.2.2]
  decide

/-! ## Finite rank arithmetic for the early test

This part is conditional on the uniform interleaving model in the analysis.
It does not derive that model for later merges. The following counts only
refer to the changed comparisons, including the direction test on the
immediately following insertion. -/
namespace Early

/-- Number of ways of choosing k slots out of n by considering the first slot. -/
def placements : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => placements n k + placements n (k+1)

/-- Conditional on t winning and x below t, restrict to x, the six keys
below t in its seven, and the other seven with maximum b. Rank i is
zero-based from the top in this fourteen-key order. For x to beat all
six there must be six positions for them strictly below x. If i > 0,
then x also loses to b, saving the test against t. -/
def gainsAt (i : Nat) := if i = 0 then 0 else placements (13-i) 6
def gains := ((List.range 14).map gainsAt).sum
def possibilities := 14 * placements 13 6

theorem rankCount :
    gains = 1716 ∧ possibilities = 24024 ∧ 14 * gains = possibilities := by
  decide +kernel

/-- t wins with mass 14/29. In that case x lies below t with mass
29/30 and above t with mass 1/30. Above t the early test costs one
additional comparison. Clear denominators to express net gain 1/58. -/
theorem gainPerPair :
    58 * 14 * 29 * gains =
      29 * 30 * possibilities + 58 * 14 * possibilities := by
  rw [rankCount.1,rankCount.2.1]

/-- A fraction 16/21 of groups per 32 keys use the test. -/
theorem gainPerKey : 2436 * 16 = 21 * 32 * 58 := by decide

end Early

#print axioms inputs_exact
#print axioms inputs_once
#print axioms build_sound
#print axioms inputs_sound
#print axioms exactLaw
#print axioms normalizedLaw
#print axioms Early.rankCount
#print axioms Early.gainPerPair
#print axioms Early.gainPerKey

end HeapBounds.Seven
