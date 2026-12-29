import HeapBounds.GuardTrace

/-!
# Upper T: agreement for all swap-invariant prices

The physical and paid rows have the same comparison charge, including
the final guard test. They give the same expected price to all
continuations invariant under exchanging undirected children.
-/
namespace HeapBounds.HeldVisit.Posterior.UpperT
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Swap
open Boundary (u d sevenOf held)
open Encoding Finset
open scoped Classical
noncomputable section

def formula (o : fifteen.S) (f : thirtyOne.S → ℝ) :=
  (Prob.ratio 2 31 (by decide)).combine (upper o f)
    (Six.mean3 (peak o f) (center o f) (base o f))

def openAt : fifteen.Known := .d (sevenOf 0) (sevenOf 2)

def tab (o : fifteen.S) : Row :=
  ((fifteen.J false held).bind fun x => Boundary.Paid.vacant (.e false x o)).lift (by decide)

theorem upper_price (o : fifteen.S) (f : thirtyOne.S → ℝ) :
    (tab o).price f = 5 + (Boundary.Paid.vacant (.e false openAt o)).price f := by
  let q := (Boundary.Paid.vacant (.e false openAt o)).price f
  change (((fifteen.J false held).bind
    fun x => Boundary.Paid.vacant (.e false x o))).price f = _
  rw [Step.bind_price]
  change Prob.half.combine (0 + (3:ℕ) + (2:ℕ)) (0 + (3:ℕ) + (2:ℕ)) +
    Prob.half.combine q q = 5 + q
  rw [Boundary.Paid.eqAvg,Boundary.Paid.eqAvg]
  norm_num

theorem ledger (o : fifteen.S) (f : thirtyOne.S → ℝ) :
    (tab o).price f = formula o f := by
  rw [upper_price]
  unfold Boundary.Paid.vacant Level.vacant
  rw [Step.mix_price]
  let C := 4 + f (crown o)
  let H := 3 + f (other o (sevenOf 0))
  let M := 2 + f (other o (triple.unknown d u))
  let L := 1 + f (other o (sevenOf 2))
  let E := (Prob.reciprocal 7).combine H ((Prob.reciprocal 3).combine M L)
  have upperCost :
      ((thirtyOne.J true (.e false openAt o)).map Sum.inl).price f = C := by
    change ((0 + (1:ℕ) + (1:ℕ) + (1:ℕ) + (0+1:ℕ)) : ℝ) + f (crown o) = _
    norm_num [C]
  have lowerCost : (thirtyOne.K true (.e false openAt o)).price f =
      (Prob.reciprocal 30).combine C E := by
    change (Step.mix (Prob.reciprocal 30)
      ((thirtyOne.J true (.e false openAt o)).map Sum.inl)
      (((fifteen.K true openAt).map (fifteen.guardOut false o)).lift (w := 8) (by decide))).price f = _
    erw [Step.mix_price,upperCost]
    apply congrArg ((Prob.reciprocal 30).combine C)
    let p := Prob.reciprocal 7
    let q := Prob.reciprocal 3
    change p.combine (0 + (1:ℕ) + (1:ℕ) + (1:ℕ))
        (q.combine (0 + (1:ℕ) + (1:ℕ)) (0 + (1:ℕ))) +
      p.combine (f (other o (sevenOf 0)))
        (q.combine (f (other o (triple.unknown d u))) (f (other o (sevenOf 2)))) = E
    simp only [E,H,M,L,p,q,Prob.combine]
    push_cast
    ring
  rw [upperCost,lowerCost]
  simp only [C,E,H,M,L,formula,upper,Six.mean3,peak,center,base,
    Prob.combine,Prob.reciprocal,Prob.ratio]
  push_cast
  ring

variable {i : Inventory31} {z : Staged} {h : Log} {p : Prog} {v : Val}

theorem fraction (D : Early.Frame p h) : (guardT D).Nonempty :=
  (nonempty_split (both D).1 (by decide) (guardT_count D)).1

theorem average (e : Executes i.make v h z) (U : Prepared z h) (seen : Seen 31 p h)
    (lost : z.held.win.known = false) (f : thirtyOne.S → ℝ) :
    avg (guardT (U.frame seen)) (evaluate z f) = formula (read15 (.ready z.ready)) f := by
  let D := U.frame seen
  let o := read15 (.ready z.ready)
  let a := high (guardT D) D.y D.t
  let b := low (guardT D) D.y D.t
  let H := upper o f
  let K := Six.mean3 (peak o f) (center o f) (base o f)
  have split : (∑ σ ∈ a, evaluate z f σ) + (∑ σ ∈ b, evaluate z f σ) =
      ∑ σ ∈ guardT D, evaluate z f σ :=
    sum_filter_add_sum_filter_not _ (fun σ => value σ D.y > value σ D.t) _
  have top : (∑ σ ∈ a, evaluate z f σ) = a.card * H := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl (fun _ h => ite_eq_left (mem_filter.mp h).2)
  have bot : (∑ σ ∈ b, evaluate z f σ) = b.card * K := by
    have l : (∑ σ ∈ guard_tail D, Six.reward z.held.win z.y (peak o f) (center o f)
        (base o f) σ) = (guard_tail D).card * K := Six.conditional e U seen lost _ _ _
    rw [guard_tail_eq] at l
    exact (sum_congr rfl (s₁ := b) (f := evaluate z f)
      (g := Six.reward z.held.win z.y (peak o f) (center o f) (base o f))
      (fun _ h => ite_eq_right (mem_filter.mp h).2)).trans l
  have count : (31:ℝ) * a.card = 2 * (guardT D).card := by exact_mod_cast guard_upper D
  have parts : (a.card : ℝ) + b.card = (guardT D).card := by
    exact_mod_cast card_filter_add_card_filter_not (s := guardT D) (fun σ => value σ D.y > value σ D.t)
  have ha : (a.card : ℝ) = (guardT D).card * (2/31) := by linarith
  have hb : (b.card : ℝ) = (guardT D).card * (1-2/31) := by linarith
  have nz : ((guardT D).card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (fraction D)).ne'
  change (∑ σ ∈ guardT D, evaluate z f σ) / (guardT D).card =
    (Prob.ratio 2 31 (by decide)).combine H K
  rw [← split,top,bot,ha,hb,div_eq_iff nz,Prob.combine,Prob.ratio]
  push_cast
  ring

variable (lab : i.labels.Perm (List.range 31)) {σ : Ranks 31}
    (e : Executes i.make (value σ) h z) (U : Prepared z h)

theorem empirical (ha : kind z.held.alt = 2) (hw : kind z.held.win = 2)
    (f : thirtyOne.S → ℝ) :
    (physical lab (U.frame (reach e U stop)) z).highT.price f =
      formula (read15 (.ready z.ready)) f := by
  let D := U.frame (reach e U stop)
  change (observed lab (guardT D) (bound_t z)).price _ = _
  rw [observed_price lab (fraction D)]
  exact (avg_congr _ (fun _ h => physical_rate lab e U ha hw h f)).trans
    (average e U (reach e U stop) (two _ hw).1 f)

theorem tab_access {x y : fifteen.S} (q : r15.state x y) :
    Agree r31.state (tab x) (tab y) := by
  apply Agree.lift
  apply (Agree.refl _).bind
  intro a b h
  subst b
  apply law31.vacant
  apply Pattern.Dir.e _ q
  have g := Storage.refl31 (fifteen.dir (.inl a) x)
  change r15.output (.inl (.d (.inl a) x)) (.inl (.d (.inl a) x)) at g
  cases g with
  | l t =>
    cases t with
    | d s _ =>
      cases s with
      | l k => exact k

theorem agree (ha : kind z.held.alt = 2) (hw : kind z.held.win = 2) :
    Agree r31.state (physical lab (U.frame (reach e U stop)) z).highT (planned z).highT := by
  intro f g h
  rw [empirical lab e U ha hw,← ledger]
  exact tab_access (Storage.code_on_cut e) h

theorem zero_diff (ha : kind z.held.alt = 2) (hw : kind z.held.win = 2)
    (f : thirtyOne.S → ℝ) (s : Related r31.state f f) :
    diff (physical lab (U.frame (reach e U stop)) z).highT (planned z).highT f = 0 :=
  sub_eq_zero.mpr (agree lab e U ha hw s)

end
end HeapBounds.HeldVisit.Posterior.UpperT
#print axioms HeapBounds.HeldVisit.Posterior.UpperT.empirical
#print axioms HeapBounds.HeldVisit.Posterior.UpperT.ledger
#print axioms HeapBounds.HeldVisit.Posterior.UpperT.agree
#print axioms HeapBounds.HeldVisit.Posterior.UpperT.zero_diff
