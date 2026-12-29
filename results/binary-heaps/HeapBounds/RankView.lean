import HeapBounds.StoredLaw

/-!
# Iterated conditional laws of projected rank orders

A view is a descending subsequence of the same physical rank assignment.
Every internal order has one common multiplicity. Restricting, deleting
a confirmed maximum and projecting through a shuffle each preserve the
property. Statements remain valid on empty conditioning events.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open scoped Classical
noncomputable section

structure View (s : Sample) (A : Orders) where
  read : Ranks 31 → Word
  number : ℕ
  sorted : ∀ σ ∈ s, Sorted (value σ) (read σ)
  mem : ∀ σ ∈ s, read σ ∈ A
  count : ∀ (P : Word → Prop) [DecidablePred P],
    (s.filter fun σ => P (read σ)).card = number * (A.filter P).card

namespace View
variable {s : Sample} {A B : Orders} {m n x y : ℕ} {r : Side}

theorem size (u : View s A) : s.card = u.number * A.card := by
  simpa only [filter_true] using u.count (fun _ => True)

def project (u : View s A) (f : Word → Word) (k : ℕ)
    (sorted : ∀ σ ∈ s, Sorted (value σ) (f (u.read σ)))
    (mem : ∀ w ∈ A, f w ∈ B)
    (count : ∀ (P : Word → Prop) [DecidablePred P],
      (A.filter fun w => P (f w)).card = k * (B.filter P).card) :
    View s B where
  read σ := f (u.read σ)
  number := u.number * k
  sorted := sorted
  mem σ h := mem _ (u.mem σ h)
  count := by
    intro P _
    rw [u.count (fun w => P (f w)),count P,Nat.mul_assoc]

def transport (u : View s A) (eq : A = B) : View s B := eq ▸ u

def take (u : View s A) (P : Word → Prop) [DecidablePred P] (T : Sample)
    (test : ∀ σ, σ ∈ T ↔ σ ∈ s ∧ P (u.read σ)) :
    View T (A.filter P) where
  read := u.read
  number := u.number
  sorted σ h := u.sorted σ ((test σ).mp h).1
  mem σ h := mem_filter.mpr ⟨u.mem σ ((test σ).mp h).1,((test σ).mp h).2⟩
  count := by
    intro Q _
    have eq : T = s.filter fun σ => P (u.read σ) := by
      ext σ; rw [test,mem_filter]
    rw [eq,filter_filter,filter_filter,u.count (fun w => P w ∧ Q w)]

def remove (u : View s A) (t : Top A x) : View s (residual A x) := by
  refine u.project List.tail 1 (fun σ h => (u.sorted σ h).tail) ?_ ?_
  · intro w hw
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨hw,t w hw⟩,rfl⟩
  · intro P _
    have eq := residual_filter A x P
    rw [filter_true_of_mem t] at eq
    rw [one_mul,eq]

def projectLeft (u : View s (pool A B)) (a : Family r true m A) (b : Family r false n B) :
    View s A := by
  refine u.project (left r) (B.card * (m+n).choose m)
    (fun σ h => (u.sorted σ h).filter r) (fun w hw => ((mem_pool a b w).mp hw).1) ?_
  intro P _
  rw [project_left_card a b P]
  ring

def projectRight (u : View s (pool A B)) (a : Family r true m A) (b : Family r false n B) :
    View s B :=
  (u.transport (pool_flip a b)).projectLeft
    (show Family (opposite r) true n B from opposite_family b)
    (show Family (opposite r) false m A from opposite_family a)

def ambient {p : Prog} {h : Log} (D : Frame p h) :
    View (paths 31 p h) (addKey D.y D.held.full) where
  read := word
  number := 1
  sorted σ _ := sorted_word σ
  mem σ ht := by rw [← D.full_support]; exact mem_image_of_mem _ ht
  count := by
    intro P _
    rw [conditional_event_card,D.full_support,one_mul]

theorem top_iff {w : Word} {v : Val} (sorted : Sorted v w)
    (a : Family r true m A) (b : Family r false n B)
    (ax : Top A x) (by' : Top B y) (hw : w ∈ pool A B) :
    w.head? = some x ↔ v x > v y := by
  obtain ⟨l,t⟩ := (mem_pool a b w).mp hw
  have sx := head_of_pure_top a ax ⟨_,l⟩
  have sy := head_of_pure_top b by' ⟨_,t⟩
  have ne : x ≠ y := by intro e; rw [e,sy] at sx; contradiction
  have hx := ax _ l
  have hy := by' _ t
  cases w with
  | nil => simp [left] at hx
  | cons j w =>
    have high := (List.pairwise_cons.mp sorted).1
    cases h : r j with
    | true =>
      simp [left,h] at hx
      subst j
      have mem : y ∈ w := by
        simp only [right,List.filter_cons,sx,Bool.not_true,Bool.false_eq_true,ite_false] at hy
        exact (List.mem_filter.mp (List.mem_of_mem_head? hy)).1
      simp [high y mem]
    | false =>
      simp [right,h] at hy
      subst j
      have mem : x ∈ w := by
        simp only [left,List.filter_cons,sy,Bool.false_eq_true,ite_false] at hx
        exact (List.mem_filter.mp (List.mem_of_mem_head? hx)).1
      simp [ne.symm,not_lt.mpr (high x mem).le]

theorem top_one (x : ℕ) : Top (singletonKey x) x := by
  intro w hw
  simp only [singletonKey,mem_singleton] at hw
  simp [hw]

def firstLeft (u : View s (pool A B)) (a : Family r true (m+1) A)
    (b : Family r false (n+1) B) (ax : Top A x) (by' : Top B y) :
    View (high s x y) (pool (residual A x) B) := by
  by_cases ne : (pool A B).Nonempty
  · have sx := head_of_pure_top a ax (pool_components ne).1
    let cut := u.take (fun w => w.head? = some x) (high s x y) (by
      intro σ
      rw [high,mem_filter]
      exact and_congr_right fun ht =>
        (top_iff (u.sorted σ ht) a b ax by' (u.mem σ ht)).symm)
    refine cut.project List.tail 1 (fun σ h => (cut.sorted σ h).tail) ?_ ?_
    · intro w hw
      rw [← residual_left a b x sx]
      exact mem_image.mpr ⟨w,hw,rfl⟩
    · intro P _
      rw [one_mul,residual_filter,← residual_left a b x sx]
  · have empty : s = ∅ := eq_empty_of_forall_notMem (fun σ h => ne ⟨_,u.mem σ h⟩)
    rw [empty,high,filter_empty]
    exact ⟨word,0,fun _ h => False.elim (notMem_empty _ h),
      fun _ h => False.elim (notMem_empty _ h),by simp⟩

theorem flip_high (u : View s (pool A B)) (a : Family r true m A)
    (b : Family r false n B) (ax : Top A x) (by' : Top B y) :
    low s x y = high s y x := by
  ext σ
  rw [low,high,mem_filter,mem_filter]
  apply and_congr_right
  intro h
  have t := top_iff (u.sorted σ h) a b ax by' (u.mem σ h)
  have a' : Family (opposite r) true n B := opposite_family b
  have b' : Family (opposite r) false m A := opposite_family a
  have w : u.read σ ∈ pool B A :=
    (congrArg (fun E : Orders => u.read σ ∈ E) (pool_flip a b)).mp (u.mem σ h)
  have f := top_iff (u.sorted σ h) a' b' by' ax w
  rw [← t,← f,← (head_iff a b ax by' _ (u.mem σ h)).2,← (head_iff a' b' by' ax _ w).2]
  have ne : u.read σ ≠ [] := by
    intro empty
    have p := ax _ ((mem_pool a b _).mp (u.mem σ h)).1
    rw [empty] at p
    contradiction
  cases e : u.read σ with
  | nil => contradiction
  | cons => simp [takes,opposite]

def firstRight (u : View s (pool A B)) (a : Family r true (m+1) A)
    (b : Family r false (n+1) B) (ax : Top A x) (by' : Top B y) :
    View (low s x y) (pool A (residual B y)) := by
  rw [u.flip_high a b ax by',pool_flip a (family_residual b y)]
  exact (u.transport (pool_flip a b)).firstLeft
    (show Family (opposite r) true (n+1) B from opposite_family b)
    (show Family (opposite r) false (m+1) A from opposite_family a) by' ax

theorem chance (u : View s (addKey x A)) (a : Absent x m A)
    (top : Top A y) : (m+1) * (high s x y).card = s.card := by
  let cut := u.take (fun w => w.head? = some x) (high s x y) (by
    intro σ
    rw [high,mem_filter]
    exact and_congr_right fun ht =>
      (top_iff (u.sorted σ ht) (singleton_family x) a (top_one x) top (u.mem σ ht)).symm)
  have v : (high s x y).card = u.number *
      ((addKey x A).filter (fun w => w.head? = some x)).card := cut.size
  rw [v,u.size,addKey_max a,addKey_card a,mul_left_comm]

def precedes (u : View s (addKey x A)) (a : Absent x (m+1) A) (top : Top A y) :
    View (low s x y) (addKey x (residual A y)) :=
  u.firstRight (singleton_family x) a (top_one x) top

def focus (u : View s (addKey x (pool A B))) (a : Family r true m A)
    (b : Family r false n B) (f : Absent x m A) (g : Absent x n B) :
    View s (addKey x A) :=
  (u.transport (addKey_assoc a b f g)).projectLeft (addKey_family a f) (plus_family b g)

end View
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.View.firstLeft
#print axioms HeapBounds.HeldVisit.Posterior.View.firstRight
#print axioms HeapBounds.HeldVisit.Posterior.View.chance
#print axioms HeapBounds.HeldVisit.Posterior.View.focus
