import HeapBounds.HeldSix

/-!
# Conditional prices inside the winning triple

After exposure the fresh key is above the winning triple with
probability 1/7. On a lower visit it beats both leaves with conditional
probability 1/3. Neither result needs the leaf order to be random.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section

namespace View
variable {s : Sample} {A B : Orders} {m n x y z : ℕ} {r : Side}

/-- The orientation is inspected without using x. -/
def observeLeft (u : View s (addKey x (pool A B))) (a : Family r true m A)
    (b : Family r false n B) (fa : Absent x m A) (fb : Absent x n B)
    (ax : Top A y) (by' : Top B z) :
    View (high s y z) (addKey x (below y (pool A B))) := by
  let F := pool_family a b fa fb
  have test (σ : Ranks 31) (h : σ ∈ s) :
      (right (key x) (u.read σ)).head? = some y ↔ value σ y > value σ z :=
    top_iff ((u.sorted σ h).filter (fun i => !key x i)) a b ax by'
      ((mem_pool (singleton_family x) F _).mp (u.mem σ h)).2
  let v := u.take (fun w => (right (key x) w).head? = some y) (high s y z)
    (fun σ => by rw [high,mem_filter]; exact and_congr_right fun h => (test σ h).symm)
  exact v.transport (addKey_project F (fun w => w.head? = some y))

def orientation (u : View s (addKey x (pool A B))) (a : Family r true m A)
    (b : Family r false n B) (fa : Absent x m A) (fb : Absent x n B)
    (ax : Top A y) (by' : Top B z) :
    View (low s y z) (addKey x (below z (pool B A))) := by
  let read := u.projectRight (singleton_family x) (pool_family a b fa fb)
  rw [read.flip_high a b ax by']
  exact (u.transport (congrArg (addKey x) (pool_flip a b))).observeLeft
    (show Family (opposite r) true n B from opposite_family b)
    (show Family (opposite r) false m A from opposite_family a) fb fa by' ax

def leaveRoot (u : View s (addKey x (below y (pool A B)))) (a : Family r true (m+1) A)
    (b : Family r false n B) (fa : Absent x (m+1) A) (fb : Absent x n B)
    (sy : r y = true) : View (low s x y) (addKey x (residual A y)) := by
  have f : Absent x ((m+n)+1) (below y (pool A B)) := by
    rw [show m+n+1=m+1+n by omega]
    exact fun _ hw => pool_family a b fa fb _ (mem_filter.mp hw).1
  have eq : residual (below y (pool A B)) y = pool (residual A y) B := by
    rw [remove_below,residual_left a b y sy]
  let next := (u.precedes f (below_top _ _)).transport (congrArg (addKey x) eq)
  exact next.focus (family_residual a y) b (family_residual fa y) fb

theorem free_chance (u : View s (addKey x A)) (f : Absent x n A) {l : Word}
    (lab : ∀ w ∈ A, w.Perm l) :
    (n+1) * (s.filter fun σ => Higher (value σ) x l).card = s.card := by
  have test (σ : Ranks 31) (h : σ ∈ s) :
      (u.read σ).head? = some x ↔ Higher (value σ) x l := by
    obtain ⟨a,b⟩ := (mem_pool (singleton_family x) f _).mp (u.mem _ h)
    have one : left (key x) (u.read σ) = [x] := mem_singleton.mp a
    have perm : (u.read σ).Perm (x :: l) :=
      (List.filter_append_perm (key x) _).symm.trans
        ((show (left (key x) (u.read σ)).Perm [x] from one ▸ List.Perm.refl _).append (lab _ b))
    exact head_iff_higher (u.sorted _ h) perm
  have eq : s.filter (fun σ => Higher (value σ) x l) =
      s.filter (fun σ => (u.read σ).head? = some x) :=
    filter_congr fun _ h => (test _ h).symm
  rw [eq,u.count (fun w => w.head? = some x),u.size,addKey_card f,addKey_max f,mul_left_comm]

end View

namespace Six

def selected (a b : Triple) (v : Val) := if v a.root > v b.root then a else b

def payoff (x : ℕ) (a : Triple) (H M L : ℝ) (σ : Ranks 31) :=
  if value σ x > value σ a.root then H
  else if Higher (value σ) x [a.first,a.other] then M else L

def mean3 (H M L : ℝ) :=
  (Prob.reciprocal 7).combine H ((Prob.reciprocal 3).combine M L)

variable {s : Sample} {x : ℕ} {A B : Orders} {r : Side}

theorem binary {k : ℕ} (hk : 0 < k) (P : Ranks 31 → Prop) [DecidablePred P]
    (n : k * (s.filter P).card = s.card) (a b : ℝ) :
    ∑ σ ∈ s, (if P σ then a else b) = s.card * (Prob.reciprocal k).combine a b := by
  have e := sum_filter_add_sum_filter_not s P (fun σ => if P σ then a else b)
  have f := sum_congr (s₁ := s.filter P) rfl (f := fun i => if P i then a else b) (g := fun _ => a)
    (fun _ h => ite_eq_left (mem_filter.mp h).2)
  have g := sum_congr (s₁ := s.filter (fun σ => ¬P σ)) rfl (f := fun i => if P i then a else b) (g := fun _ => b)
    (fun _ h => ite_eq_right (mem_filter.mp h).2)
  rw [← e,f,g,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have part : ((s.filter P).card : ℝ) + (s.filter (fun σ => ¬P σ)).card = s.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := s) P
  have eq : ((s.filter (fun σ => ¬P σ)).card : ℝ) = s.card - (s.filter P).card := by
    linarith
  rw [eq,← n,Nat.cast_mul,Prob.combine,Prob.reciprocal]
  field_simp

theorem oneSide (a : Triple) (view : View s (addKey x (below a.root (pool A B))))
    (l : Family r true 3 A) (b : Family r false 3 B)
    (fa : Absent x 3 A) (fb : Absent x 3 B)
    (front : r a.root = true) (lab : ∀ w ∈ A, w.Perm a.keys)
    (H M L : ℝ) : ∑ σ ∈ s, payoff x a H M L σ = s.card * mean3 H M L := by
  have fresh : Absent x 6 (below a.root (pool A B)) :=
    fun _ h => pool_family l b fa fb _ (mem_filter.mp h).1
  have c := view.chance fresh (View.below_top _ _)
  let tail := view.leaveRoot l b fa fb front
  have labs : ∀ w ∈ residual A a.root, w.Perm [a.first,a.other] :=
    fun w hw => (lab _ ((mem_residual _ _ _).mp hw)).cons_inv
  have d := tail.free_chance (family_residual fa a.root) labs
  have e : (∑ σ ∈ high s x a.root, payoff x a H M L σ) = (high s x a.root).card * H := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    exact fun σ h => ite_eq_left (mem_filter.mp h).2
  have g : (∑ σ ∈ low s x a.root, payoff x a H M L σ) =
      (low s x a.root).card * (Prob.reciprocal 3).combine M L := by
    rw [← binary (by decide : 0 < 3) _ d]
    apply sum_congr rfl
    exact fun σ h => ite_eq_right (mem_filter.mp h).2
  have ratio : ((high s x a.root).card : ℝ) * 7 = s.card := by
    rw [mul_comm]
    exact_mod_cast c
  have part : ((high s x a.root).card : ℝ) + (low s x a.root).card = s.card :=
    by exact_mod_cast card_filter_add_card_filter_not (s := s) (fun σ => value σ x > value σ a.root)
  rw [← show (∑ σ ∈ high s x a.root, payoff x a H M L σ) +
      (∑ σ ∈ low s x a.root, payoff x a H M L σ) =
      ∑ σ ∈ s, payoff x a H M L σ from
    sum_filter_add_sum_filter_not s (fun σ => value σ x > value σ a.root) _,
    e,g,mean3]
  have h : ((high s x a.root).card : ℝ) = s.card / 7 := by linarith
  have k : ((low s x a.root).card : ℝ) = s.card * (1-1/7) := by linarith
  rw [h,k]
  simp only [Prob.combine,Prob.reciprocal]
  push_cast
  ring

theorem six_mean (a b : Triple) (view : View s (addKey x (pool A B)))
    (l : Family r true 3 A) (w : Family r false 3 B)
    (fa : Absent x 3 A) (fb : Absent x 3 B)
    (ta : Top A a.root) (tb : Top B b.root)
    (la : ∀ w ∈ A, w.Perm a.keys) (lb : ∀ w ∈ B, w.Perm b.keys)
    (H M L : ℝ) :
    (∑ σ ∈ s, payoff x (selected a b (value σ)) H M L σ) = s.card * mean3 H M L := by
  by_cases ne : s.Nonempty
  · obtain ⟨σ,hσ⟩ := ne
    have m := view.mem σ hσ
    have n := pool_components (pool_components (A := singletonKey x) ⟨_,m⟩).2
    let f := fun σ => payoff x (selected a b (value σ)) H M L σ
    let i := high s a.root b.root
    let j := low s a.root b.root
    have s1 : (∑ σ ∈ i, f σ) = i.card * mean3 H M L := by
      rw [← oneSide a (view.observeLeft l w fa fb ta tb) l w fa fb
        (head_of_pure_top l ta n.1) la]
      refine sum_congr rfl ?_
      intro τ ht
      have gt := (mem_filter.mp ht).2
      simp only [f,selected,ite_eq_left gt]
    have r' : Family (opposite r) true 3 B := opposite_family w
    have l' : Family (opposite r) false 3 A := opposite_family l
    have s2 : (∑ σ ∈ j, f σ) = j.card * mean3 H M L := by
      rw [← oneSide b (view.orientation l w fa fb ta tb) r' l' fb fa
        (head_of_pure_top r' tb n.2) lb]
      refine sum_congr rfl ?_
      intro τ ht
      have gt := (mem_filter.mp ht).2
      simp only [f,selected,ite_eq_right gt]
    have split : (∑ σ ∈ i, f σ) + (∑ σ ∈ j, f σ) = ∑ σ ∈ s, f σ :=
      sum_filter_add_sum_filter_not s (fun σ => value σ a.root > value σ b.root) f
    have c : i.card + j.card = s.card :=
      card_filter_add_card_filter_not (s := s) (fun σ => value σ a.root > value σ b.root)
    rw [s1,s2,← add_mul,← Nat.cast_add,c] at split
    exact split.symm
  · simp [not_nonempty_iff_eq_empty.mp ne]

def reward (t : Block) (x : ℕ) (H M L : ℝ) (σ : Ranks 31) :=
  payoff x (selected t.first t.other (value σ)) H M L σ

variable {i : Inventory31} {v : Val} {h : Log} {z : Staged} {p : Prog}
    (e : Executes i.make v h z) (u : Prepared z h) (seen : Seen 31 p h)

include e in
theorem conditional (lost : z.held.win.known = false) (H M L : ℝ) :
    let s := guard_tail (u.frame seen)
    (∑ σ ∈ s, reward z.held.win z.y H M L σ) = s.card * mean3 H M L := by
  obtain ⟨l,r⟩ := maxima e u seen lost
  exact six_mean _ _ (law e u seen lost) (left z h) (right u) (avoidL u) (avoidR u)
    l r (fun _ h => ((mem_orders _).mp h).1) (fun _ h => ((mem_orders _).mp h).1) H M L

end Six
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Six.conditional
