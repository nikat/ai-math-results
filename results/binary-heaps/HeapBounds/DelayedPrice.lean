import HeapBounds.LooseLeaves

/-!
# Delayed test inside a type-two winner

The price when the open triple is visited low is the mean of its two
leaf outcomes. Both orders survive the entire original transcript.
-/
namespace HeapBounds.HeldVisit.Posterior.Six
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section

variable {s : Sample} {x : ℕ} {A B : Orders} {r : Side}

def delayed (x : ℕ) (a : Triple) (H M L : ℝ) (σ : Ranks 31) :=
  if value σ x > value σ a.root then H
  else if value σ x > value σ a.first then M else L

def delayMean (H M L : ℝ) :=
  (Prob.reciprocal 7).combine H (Prob.half.combine M L)

theorem delay_sums (a : Triple) (view : View s (addKey x (below a.root (pool A B))))
    (l : Family r true 3 A) (b : Family r false 3 B)
    (fa : Absent x 3 A) (fb : Absent x 3 B)
    (front : r a.root = true) (lab : residual A a.root = leafPair a) (ne : a.first ≠ a.other)
    (H M L : ℝ) : ∑ σ ∈ s, delayed x a H M L σ = s.card * delayMean H M L := by
  have fresh : Absent x 6 (below a.root (pool A B)) :=
    fun _ h => pool_family l b fa fb _ (mem_filter.mp h).1
  have c := view.chance fresh (View.below_top _ _)
  let tail := view.leaveRoot l b fa fb front
  have f : Absent x 2 (leafPair a) := by rw [← lab]; exact family_residual fa a.root
  have d := leaf_half (tail.transport (congrArg (addKey x) lab)) ne f
  have e : (∑ σ ∈ high s x a.root, delayed x a H M L σ) = (high s x a.root).card * H := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    exact fun σ h => ite_eq_left (mem_filter.mp h).2
  have g : (∑ σ ∈ low s x a.root, delayed x a H M L σ) =
      (low s x a.root).card * Prob.half.combine M L := by
    rw [Prob.half,← binary (by decide : 0 < 2) (fun σ => value σ x > value σ a.first) d]
    apply sum_congr rfl
    exact fun σ h => ite_eq_right (mem_filter.mp h).2
  have ratio : ((high s x a.root).card : ℝ) * 7 = s.card := by
    rw [mul_comm]
    exact_mod_cast c
  have part : ((high s x a.root).card : ℝ) + (low s x a.root).card = s.card :=
    by exact_mod_cast card_filter_add_card_filter_not (s := s) (fun σ => value σ x > value σ a.root)
  rw [← show (∑ σ ∈ high s x a.root, delayed x a H M L σ) +
      (∑ σ ∈ low s x a.root, delayed x a H M L σ) =
      ∑ σ ∈ s, delayed x a H M L σ from
    sum_filter_add_sum_filter_not s (fun σ => value σ x > value σ a.root) _,
    e,g,delayMean]
  have h : ((high s x a.root).card : ℝ) = s.card / 7 := by linarith
  have k : ((low s x a.root).card : ℝ) = s.card * (1-1/7) := by linarith
  rw [h,k]
  simp only [Prob.combine,Prob.half,Prob.reciprocal]
  push_cast
  ring

theorem delay_sum (a b : Triple) (view : View s (addKey x (pool A B)))
    (l : Family r true 3 A) (w : Family r false 3 B)
    (fa : Absent x 3 A) (fb : Absent x 3 B)
    (ta : Top A a.root) (tb : Top B b.root)
    (free : A.Nonempty → B.Nonempty → residual A a.root = leafPair a ∧ residual B b.root = leafPair b)
    (na : a.first ≠ a.other) (nb : b.first ≠ b.other)
    (H M L : ℝ) :
    (∑ σ ∈ s, delayed x (selected a b (value σ)) H M L σ) = s.card * delayMean H M L := by
  by_cases ne : s.Nonempty
  · obtain ⟨σ,hσ⟩ := ne
    have m := view.mem σ hσ
    have n := pool_components (pool_components (A := singletonKey x) ⟨_,m⟩).2
    obtain ⟨la,lb⟩ := free n.1 n.2
    let f := fun σ => delayed x (selected a b (value σ)) H M L σ
    let i := high s a.root b.root
    let j := low s a.root b.root
    have s1 : (∑ σ ∈ i, f σ) = i.card * delayMean H M L := by
      rw [← delay_sums a (view.observeLeft l w fa fb ta tb) l w fa fb
        (head_of_pure_top l ta n.1) la na]
      refine sum_congr rfl ?_
      intro τ ht
      have gt := (mem_filter.mp ht).2
      simp only [f,selected,ite_eq_left gt]
    have r' : Family (opposite r) true 3 B := opposite_family w
    have l' : Family (opposite r) false 3 A := opposite_family l
    have s2 : (∑ σ ∈ j, f σ) = j.card * delayMean H M L := by
      rw [← delay_sums b (view.orientation l w fa fb ta tb) r' l' fb fa
        (head_of_pure_top r' tb n.2) lb nb]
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

def delayReward (t : Block) (x : ℕ) (H M L : ℝ) (σ : Ranks 31) :=
  delayed x (selected t.first t.other (value σ)) H M L σ

variable {i : Inventory31} {v : Val} {h : Log} {z : Staged} {p : Prog}
    (e : Executes i.make v h z) (u : Prepared z h) (seen : Seen 31 p h)

include e in
theorem delayed_price (k : kind z.held.win = 2) (H M L : ℝ)
    (view : View s (addKey z.y (u.frame seen).A)) :
    (∑ σ ∈ s, delayReward z.held.win z.y H M L σ) = s.card * delayMean H M L := by
  have lost := (UpperT.two _ k).1
  let law := view.transport (congrArg (addKey z.y) (split e u seen lost))
  obtain ⟨l,r⟩ := maxima e u seen lost
  have nd := List.nodup_append.mp (List.nodup_cons.mp (nodup u)).2
  have ne (t : Triple) (d : t.keys.Nodup) : t.first ≠ t.other :=
    fun eq => (List.nodup_cons.mp (List.nodup_cons.mp d).2).1 (by simp [eq])
  exact delay_sum _ _ law (left z h) (right u) (avoidL u) (avoidR u) l r
    (free_orders e u seen k) (ne _ nd.1) (ne _ nd.2.1) H M L

end
end HeapBounds.HeldVisit.Posterior.Six
#print axioms HeapBounds.HeldVisit.Posterior.Six.delayed_price
