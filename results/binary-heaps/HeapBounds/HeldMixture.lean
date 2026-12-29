import HeapBounds.HeldPosterior

/-!
# Prices of the two real insertions conditional on the first decisions

The charge for the two maxima and, when needed, the ready exposure is
exactly the initial term in the paid ledger. The conditional continuation
prices retain both the comparison count and the marked heap.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open HeapBounds.Inventory.Lower (uCode dCode)
open Encoding
open scoped Classical
noncomputable section

abbrev Sample := Finset (Ranks 31)
abbrev Statistic := Ranks 31 → ℝ

def avg (s : Sample) (g : Statistic) := (∑ σ ∈ s, g σ) / s.card

theorem avg_sum (s : Sample) (g : Statistic) :
    s.card * avg s g = ∑ σ ∈ s, g σ := by
  by_cases z : s.card = 0
  · simp [card_eq_zero.mp z]
  rw [avg,mul_div_cancel₀ _ (by exact_mod_cast z : (s.card : ℝ) ≠ 0)]

theorem avg_congr (s : Sample) {f g : Statistic} (e : ∀ σ ∈ s, f σ = g σ) :
    avg s f = avg s g := congrArg (fun t : ℝ => t / s.card) (sum_congr rfl e)

theorem avg_incr {s : Sample} (hs : s.Nonempty) (c : ℝ) (g : Statistic) :
    avg s (fun σ => c + g σ) = c + avg s g :=
  (rankSet s hs).add _ _ |>.trans (congrArg (· + avg s g) ((rankSet s hs).const c))

theorem avg_split {s a b : Sample} (hs : s.Nonempty)
    (P : Ranks 31 → Prop) [DecidablePred P] (ha : a = s.filter P)
    (hb : b = s.filter (fun σ => ¬P σ)) (p : Prob)
    (size : (a.card : ℝ) = s.card * p.val) (g : Statistic) :
    avg s g = p.combine (avg a g) (avg b g) := by
  subst a b
  have ne : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  have counts : ((s.filter P).card : ℝ) + (s.filter (fun σ => ¬P σ)).card = s.card :=
    by exact_mod_cast card_filter_add_card_filter_not (s := s) P
  have left : s.card * (1 - p.val) = ((s.filter (fun σ => ¬P σ)).card : ℝ) := by
    rw [mul_sub,mul_one,← size]
    linarith
  apply mul_left_cancel₀ ne
  rw [Prob.combine,mul_add,← mul_assoc,← mul_assoc _ (1-_),← size,left,
    avg_sum,avg_sum,avg_sum,sum_filter_add_sum_filter_not]

theorem avg_one {s : Sample} (hs : s.Nonempty)
    (P : Ranks 31 → Prop) [DecidablePred P] (n : ℕ) (hn : 0 < n)
    (h : n * (s.filter P).card = s.card) (g : Statistic) :
    avg s g = (Prob.reciprocal n).combine (avg (s.filter P) g)
      (avg (s.filter fun σ => ¬P σ) g) := by
  apply avg_split hs P rfl rfl
  change _ = (s.card : ℝ) * (1/n)
  rw [← h,Nat.cast_mul]
  field_simp

variable {p : Prog} {h : Log} (D : Frame p h)

include D in
theorem paths_nonempty : (paths 31 p h).Nonempty := by
  rw [← card_pos,paths_card D]
  exact Nat.mul_pos (by decide) (card_pos.mpr D.held.nonempty)

theorem both : (onT D).Nonempty ∧ (onU D).Nonempty := by
  have ne := card_pos.mpr (paths_nonempty D)
  have c := first D
  rw [← card_pos,← card_pos]; omega

def tWeight := Prob.ratio 14 29 (by decide)

theorem average_top (g : Statistic) :
    avg (paths 31 p h) g = tWeight.combine (avg (onT D) g) (avg (onU D) g) := by
  let P := fun σ : Ranks 31 => ¬value σ D.u > value σ D.t
  have he : onT D = (paths 31 p h).filter P := by
    ext σ
    rw [mem_filter]
    exact onT_mem D σ
  have le : onU D = (paths 31 p h).filter (fun σ => ¬P σ) := by
    ext σ
    simp only [onU_mem,mem_filter,P,not_not]
  apply avg_split (paths_nonempty D) P he le
  have c : (29 : ℝ) * (onT D).card = 14 * (paths 31 p h).card := by
    exact_mod_cast (first D).1
  norm_num [tWeight,Prob.ratio]
  linarith

variable {i : Inventory31} {z : Staged} {v : Val}
  (e : Executes i.make v h z) (u : Prepared z h) (seen : Seen 31 p h)

def leftTest (z : Staged) (σ : Ranks 31) :=
  value σ z.ready.first.root > value σ z.ready.other.root

def selectL (z : Staged) (s : Sample) := s.filter (leftTest z)
def selectR (z : Staged) (s : Sample) := s.filter (fun σ => ¬leftTest z σ)

theorem insidePosition {j k : ℕ} (jU : j ∈ D.UL) (kU : k ∈ D.UL) (σ : Ranks 31) :
    (partnerWord D σ).idxOf j ≤ (partnerWord D σ).idxOf k ↔ value σ j ≥ value σ k := by
  have small (a) (ha : a ∈ D.UL) : a < 31 :=
    List.mem_range.mp (D.labels.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right D.TL ha))))
  have side (a) (ha : a ∈ D.UL) : (!D.s a) = true := by simp [D.sideU a ha]
  have skipX (a) (ha : a ∈ D.UL) : (!key D.x a) = true := by
    have ne : a ≠ D.x := fun f => D.fresh.2.2.2.2 (f ▸ ha)
    simp [key,ne]
  have skipY (a) (ha : a ∈ D.UL) : (!key D.y a) = true := by
    have ne : a ≠ D.y := fun f => D.fresh.2.2.1 (f ▸ ha)
    simp [key,ne]
  rw [partnerWord,old,projected,right,right,right,
    position_filter (s := fun a => !D.s a) (side _ jU) (side _ kU),
    position_filter (s := fun a => !key D.x a) (skipX _ jU) (skipX _ kU),
    position_filter (s := fun a => !key D.y a) (skipY _ jU) (skipY _ kU),
    word_order σ (small _ jU) (small _ kU)]

theorem orientation (σ : Ranks 31) :
    Partner.winsR z (partnerWord (u.frame seen) σ) ↔ ¬leftTest z σ := by
  rw [Partner.winsR,insidePosition,leftTest,not_lt]
  · exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_append_left _ List.mem_cons_self)

theorem left_eq :
    selectL z (onU (u.frame seen)) = choose (u.frame seen) (fun w => ¬Partner.winsR z w) := by
  ext σ
  simp only [selectL,choose,mem_filter,orientation u seen,not_not]

theorem right_eq :
    selectR z (onU (u.frame seen)) = choose (u.frame seen) (Partner.winsR z) := by
  ext σ
  simp only [selectR,choose,mem_filter,orientation u seen]

include e in
theorem fair_ready (lost : z.ready.known = false) :
    2 * (selectR z (onU (u.frame seen))).card = (onU (u.frame seen)).card := by
  have count : 2 * (suborders (u.frame seen) (Partner.winsR z)).card =
      (u.frame seen).U.card := Partner.fair e u seen lost
  have ne := card_pos.mpr (u.frame seen).existsOrders.2
  have ok : witness (u.frame seen) (Partner.winsR z) := card_pos.mp (by omega)
  rw [right_eq]
  exact projected_count _ _ ok 2 count

include e in
theorem mix_ready (lost : z.ready.known = false) (g : Statistic) :
    let s := onU (u.frame seen)
    avg s g = Prob.half.combine (avg (selectL z s) g) (avg (selectR z s) g) := by
  have a := fair_ready e u seen lost
  have b := card_filter_add_card_filter_not (s := onU (u.frame seen)) (leftTest z)
  unfold selectR at a
  exact avg_one (both (u.frame seen)).2 (leftTest z) 2 (by decide) (by omega) g

theorem kind_lt (a : Block) : kind a < 5 := by
  unfold kind
  cases a.known <;> cases a.first.known <;> cases a.other.known <;> decide

theorem ready_lt (a : Ready) : a.code < 50 := by
  have m := kind_lt a.first
  have n := kind_lt a.other
  unfold Ready.code dCode uCode
  split <;> omega

theorem unexposed (a : Ready) : a.code < 25 ↔ a.known = false := by
  have m := kind_lt a.first
  have n := kind_lt a.other
  cases h : a.known <;> simp [Ready.code,dCode,uCode,h] <;> omega

def rate (q : Prog) (g : Statistic) (σ : Ranks 31) := (q.cost (value σ) : ℝ) + g σ
def tPlan (z : Staged) := z.insert (regular z.x z.held.win.root z.held.alt.root (attach z finish))
def skipPlan (z : Staged) :=
  partnerInsert z.x z.y true (.ready z.ready) z.held.win z.held.alt finish

def orientPlan (z : Staged) (w b : Block) :=
  if kind w = 2 then
    partnerInsert z.x z.y true (.node z.ready.root .D (.seven w) (.seven b))
      z.held.win z.held.alt finish
  else
    partnerInsert z.x z.y (decide (kind w = 3))
      (.node z.ready.root .D (.seven z.held.win) (.seven z.held.alt)) w b finish

def leftPlan (z : Staged) := orientPlan z z.ready.first z.ready.other
def rightPlan (z : Staged) := orientPlan z z.ready.other z.ready.first

/-- Only the comparisons that select the initial branch and its optional
orientation are removed. All later tests remain on the original labels. -/
def afterU (z : Staged) (s : Sample) (g : Statistic) :=
  if z.ready.code = 18 then avg s (rate (skipPlan z) g)
  else if z.ready.code < 25 then
    Prob.half.combine (avg (selectL z s) (rate (leftPlan z) g))
      (avg (selectR z s) (rate (rightPlan z) g))
  else avg s (rate (leftPlan z) g)

def inspection (c : ℕ) : ℝ := if c = 18 then 0 else if c < 25 then 1 else 0

theorem partner_plan (z : Staged) :
    partner z finish =
      if z.ready.code = 18 then skipPlan z
      else if z.ready.known then leftPlan z
      else greater z.ready.first.root z.ready.other.root (leftPlan z) (rightPlan z) := rfl

include e in
theorem partner_avg (g : Statistic) :
    let s := onU (u.frame seen)
    avg s (rate (partner z finish) g) =
      inspection z.ready.code + afterU z s g := by
  let s := onU (u.frame seen)
  rw [partner_plan]
  by_cases skip : z.ready.code = 18
  · simp only [inspection,afterU,skip,ite_true,zero_add]
  simp only [inspection,afterU,ite_eq_right skip]
  cases known : z.ready.known with
  | true =>
    have d : ¬z.ready.code < 25 := fun k => Bool.noConfusion
      (known.symm.trans ((unexposed z.ready).mp k))
    simp only [ite_eq_right d,ite_true,zero_add]
  | false =>
    have lt := (unexposed z.ready).mpr known
    simp only [lt,ite_true,Bool.false_eq_true,ite_false]
    let f := fun σ => if leftTest z σ then rate (leftPlan z) g σ else rate (rightPlan z) g σ
    have st : avg s (rate (greater z.ready.first.root z.ready.other.root (leftPlan z)
        (rightPlan z)) g) = avg s (fun σ => 1 + f σ) := by
      apply avg_congr
      intro σ _
      unfold f rate leftTest
      rw [greater_cost,Nat.cast_add,Nat.cast_one,add_assoc]
      split <;> rfl
    rw [st,avg_incr (both _).2,mix_ready e u seen known f]
    have l : avg (selectL z s) f = avg (selectL z s) (rate (leftPlan z) g) :=
      avg_congr _ fun _ h => ite_eq_left (mem_filter.mp h).2
    have r : avg (selectR z s) f = avg (selectR z s) (rate (rightPlan z) g) :=
      avg_congr _ fun _ h => ite_eq_right (mem_filter.mp h).2
    rw [l,r]

theorem initial_eq (c : ℕ) (t a : ℝ) :
    1 + tWeight.combine t (inspection c + a) - 1/58 =
      Boundary.Paid.initial c + tWeight.combine t a := by
  simp only [Boundary.Paid.initial,inspection,tWeight,Prob.combine,Prob.ratio]
  push_cast
  split_ifs <;> first | omega | ring

include e in
theorem baseline_avg (g : Statistic) :
    avg (paths 31 p h) (rate (ordinaryOrder z finish) g) - 1/58 =
      Boundary.Paid.initial z.ready.code + tWeight.combine
        (avg (onT (u.frame seen)) (rate (tPlan z) g))
        (afterU z (onU (u.frame seen)) g) := by
  let d := u.frame seen
  let f := fun σ : Ranks 31 => if value σ d.u > value σ d.t then rate (partner z finish) g σ
    else rate (tPlan z) g σ
  have x : avg (paths 31 p h) (rate (ordinaryOrder z finish) g) =
      avg (paths 31 p h) (fun σ => 1 + f σ) := by
    apply avg_congr
    intro σ _
    change (((greater d.u d.t (partner z finish) (tPlan z)).cost (value σ) : ℝ) + g σ) = _
    rw [greater_cost,Nat.cast_add,Nat.cast_one,add_assoc]
    unfold f
    split <;> rfl
  have t : avg (onT d) f = avg (onT d) (rate (tPlan z) g) :=
    avg_congr _ fun σ h => ite_eq_right ((onT_mem d σ).mp h).2
  have a : avg (onU d) f = avg (onU d) (rate (partner z finish) g) :=
    avg_congr _ fun σ h => ite_eq_left ((onU_mem d σ).mp h).2
  rw [x,avg_incr (paths_nonempty d),average_top d,t,a,partner_avg e u seen,initial_eq]

def marked (lab : i.labels.Perm (List.range 31)) (f : thirtyOne.S → ℝ) : Statistic :=
  fun σ => f (read31 (actualRun lab σ).output)

include u in
/-- The actual early comparison program realizes the charged root split,
for every price on terminal marks at every reachable build transcript. -/
theorem joint_split (lab : i.labels.Perm (List.range 31)) {σ : Ranks 31}
    (exec : Executes i.make (value σ) h z) (f : thirtyOne.S → ℝ) :
    let d := u.frame (reach exec u stop)
    (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty exec)).price f =
      Boundary.Paid.initial z.ready.code + tWeight.combine
        (avg (onT d) (rate (tPlan z) (marked lab f)))
        (afterU z (onU d) (marked lab f)) := by
  rw [joint_rebate lab exec u]
  exact baseline_avg exec u (reach exec u stop) (marked lab f)

end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.fair_ready
#print axioms HeapBounds.HeldVisit.Posterior.joint_split
