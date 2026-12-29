import HeapBounds.DelayTrace

/-!
# Agreement for the delayed upper U insertion into the held side

The guard and ordinary kernels reproduce the three slot charges and
the pending outcome. The closed partner can remain in storage order,
since the final comparison is made for swap-invariant continuations.
-/
namespace HeapBounds.HeldVisit.Posterior.UpperU
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Swap
open Boundary (u sevenOf held)
open Encoding Finset
open scoped Classical
noncomputable section

def formula (o : fifteen.S) (f : thirtyOne.S → ℝ) :=
  (Prob.ratio 2 31 (by decide)).combine (10 + f (guard o))
    ((Prob.reciprocal 15).combine (9 + f (mid o))
      (Six.delayMean (8 + f (under o duu)) (7 + f (under o due)) (6 + f (under o due))))

def openAt : fifteen.Known := .d duu (sevenOf 2)

def tab (o : fifteen.S) := (predicted held o true).guard

theorem upper_price (o : fifteen.S) (f : thirtyOne.S → ℝ) :
    (tab o).price f = 5 + (Boundary.Paid.vacant (.e true openAt o)).price f := by
  let q := (Boundary.Paid.vacant (.e true openAt o)).price f
  change ((((fifteen.J true held).tests 1).bind
    fun x => Boundary.Paid.vacant (.e true x o))).price f = _
  rw [Step.bind_price]
  change Prob.half.combine (0 + (2:ℕ) + (2:ℕ)) (0 + (2:ℕ) + (2:ℕ)) +
    (1:ℕ) + Prob.half.combine q q = 5 + q
  rw [Boundary.Paid.eqAvg,Boundary.Paid.eqAvg]
  norm_num

theorem ledger (o : fifteen.S) (f : thirtyOne.S → ℝ) :
    (tab o).price f = formula o f := by
  rw [upper_price]
  unfold Boundary.Paid.vacant Level.vacant
  rw [Step.mix_price]
  let C := 5 + f (guard o)
  let B := 4 + f (mid o)
  let E := (Prob.reciprocal 7).combine (3 + f (under o duu)) (3/2 + f (under o due))
  have h : ((thirtyOne.J true (.e true openAt o)).map Sum.inl).price f = C := by
    change ((0 + (2:ℕ) + (1:ℕ) + (1+1:ℕ)) : ℝ) + f (guard o) = _
    norm_num [C]
  have lo : (thirtyOne.K true (.e true openAt o)).price f =
      (Prob.reciprocal 30).combine C ((Prob.reciprocal 15).combine B E) := by
    change (Step.mix (Prob.reciprocal 30)
      ((thirtyOne.J true (.e true openAt o)).map Sum.inl)
      (Step.mix (Prob.reciprocal 15)
        ((((fifteen.J true openAt).map (fun z => fifteen.dir o (.inl z))).tests 1).lift (w := 8)
          (by decide))
        (((fifteen.K true openAt).map (fifteen.guardOut true o)).lift (w := 8) (by decide)))).price f = _
    erw [Step.mix_price,h,Step.mix_price]
    apply congrArg ((Prob.reciprocal 30).combine C)
    apply congrArg₂ (Prob.reciprocal 15).combine
    · change ((0 + (2:ℕ) + (1:ℕ) + (1:ℕ)) : ℝ) + f (mid o) = B
      norm_num [B]
    · change (Prob.reciprocal 7).combine (0 + (2:ℕ) + (1:ℕ)) (0 + 3/2) +
        (Prob.reciprocal 7).combine (f (under o duu)) (f (under o due)) = E
      simp only [E,Prob.combine]
      push_cast
      ring
  rw [h,lo]
  simp only [C,B,E,formula,Six.delayMean,Prob.combine,Prob.reciprocal,Prob.ratio,Prob.half]
  push_cast
  ring

theorem tab_access {x y : fifteen.S} (q : r15.state x y) :
    Agree r31.state (tab x) (tab y) := by
  unfold tab predicted
  dsimp only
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

theorem slot_avg {s : Sample} (hs : s.Nonempty) (x r : ℕ)
    (p : Prob) (a : ((high s x r).card : ℝ) = s.card * p.val)
    (ne : (high s x r).Nonempty) (c : ℝ) (g : Statistic) :
    avg s (fun σ => if value σ x > value σ r then c else g σ) =
      p.combine c (avg (low s x r) g) := by
  let f := fun σ : Ranks 31 => if value σ x > value σ r then c else g σ
  have t : avg (high s x r) f = c := by
    have k : avg (high s x r) f = avg (high s x r) (fun _ => c) :=
      avg_congr _ (fun _ h => ite_eq_left (mem_filter.mp h).2)
    exact k.trans ((rankSet _ ne).const c)
  have b : avg (low s x r) f = avg (low s x r) g :=
    avg_congr _ (fun _ h => ite_eq_right (mem_filter.mp h).2)
  exact (avg_split (a := high s x r) (b := low s x r) hs
    (fun σ => value σ x > value σ r) rfl rfl p a f).trans (congrArg₂ p.combine t b)

variable {i : Inventory31} {z : Staged} {h : Log} {p : Prog} {v : Val}

theorem average (e : Executes i.make v h z) (U : Prepared z h) (seen : Seen 31 p h)
    (Q : Word → Prop) [DecidablePred Q] (ok : witness (U.frame seen) Q)
    (ne : (guardU (U.frame seen) Q).Nonempty)
    (hw : kind z.held.win = 2) (o : fifteen.S) (f : thirtyOne.S → ℝ) :
    avg (guardU (U.frame seen) Q) (price z o f) = formula o f := by
  let D := U.frame seen
  let s := guardU D Q
  let tail := low s z.y z.ready.root
  let bottom := low tail z.y z.held.win.root
  have top : 31 * (high s z.y z.ready.root).card = 2 * s.card := retained D Q ok
  have part : (high s z.y z.ready.root).card + tail.card = s.card :=
    card_filter_add_card_filter_not (s := s) (fun σ => value σ z.y > value σ z.ready.root)
  have ns : 0 < s.card := card_pos.mpr ne
  have pos : (high s z.y z.ready.root).Nonempty := card_pos.mp (by omega)
  have nt : tail.Nonempty := card_pos.mp (by omega)
  have middle : 15 * (high tail z.y z.held.win.root).card = tail.card := middleT D Q ok
  obtain ⟨midPos,endPos⟩ := nonempty_split nt (by decide) middle
  have top' : ((high s z.y z.ready.root).card : ℝ) = s.card * (Prob.ratio 2 31 (by decide)).val := by
    have h : 31 * ((high s z.y z.ready.root).card : ℝ) = 2 * s.card := by exact_mod_cast top
    norm_num [Prob.ratio]; linarith
  have mid' : ((high tail z.y z.held.win.root).card : ℝ) = tail.card * (Prob.reciprocal 15).val := by
    have h : 15 * ((high tail z.y z.held.win.root).card : ℝ) = tail.card := by exact_mod_cast middle
    norm_num [Prob.reciprocal]; linarith
  let H := 8 + f (under o duu)
  let M := 7 + f (under o due)
  let L := 6 + f (under o due)
  let g := Six.delayReward z.held.win z.y H M L
  have bot : avg bottom g = Six.delayMean H M L := by
    have r : (∑ σ ∈ bottom, g σ) = bottom.card * Six.delayMean H M L :=
      Six.delayed_price e U seen hw H M L (lowT D Q ok)
    have nz : (bottom.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr endPos).ne'
    rw [avg,r,mul_div_cancel_left₀ _ nz]
  let rest := fun σ : Ranks 31 => if value σ z.y > value σ z.held.win.root then 9 + f (mid o)
    else g σ
  have post : avg tail rest = (Prob.reciprocal 15).combine (9 + f (mid o))
      (Six.delayMean H M L) :=
    (slot_avg nt _ _ _ mid' midPos _ g).trans (congrArg ((Prob.reciprocal 15).combine _) bot)
  exact (slot_avg ne _ _ _ top' pos _ rest).trans
    (congrArg ((Prob.ratio 2 31 (by decide)).combine _) post)

variable (lab : i.labels.Perm (List.range 31)) {σ : Ranks 31}
    (e : Executes i.make (value σ) h z) (U : Prepared z h)

theorem row {s : Sample} (hs : s.Nonempty) (Q : Word → Prop) [DecidablePred Q]
    (eq : s = choose (U.frame (reach e U stop)) Q)
    (ha : kind z.held.alt = 2) (hw : kind z.held.win = 2)
    {c : Heap} {o : fifteen.S} (root : c.root = z.ready.root)
    (repr : r15.state (read15 c) o)
    (reached : ∀ τ ∈ s, ∀ k, (ordinaryOrder z k).run (value τ) = (call z c k).run (value τ))
    {q : Prog} (b : Bound q) (cost : q = call z c finish) :
    Agree r31.state (observed lab (high s z.x z.ready.root) b) (tab o) := by
  let D := U.frame (reach e U stop)
  let seen := reach e U stop
  have ok := observations D hs Q eq
  subst s
  subst q
  have pos : (guardU D Q).Nonempty :=
    (nonempty_split hs (by decide) (guardU_count D Q ok)).1
  intro f g hg
  change (observed lab (guardU D Q) b).price f = _
  rw [observed_price lab pos]
  have act : avg (guardU D Q) (rate (call z c finish) (marked lab f)) =
      avg (guardU D Q) (price z (read15 c) f) := by
    apply avg_congr
    intro τ hτ
    obtain ⟨part,above⟩ := mem_filter.mp hτ
    exact physical_cost lab e U ha hw root
      (mem_filter.mpr ⟨(mem_filter.mp part).1,above⟩) (reached τ part) f
  rw [act,average e U seen Q ok pos hw,← ledger]
  exact tab_access repr hg

theorem skip_agree (ha : kind z.held.alt = 2) (hw : kind z.held.win = 2)
    (skip : z.ready.code = 18) :
    Agree r31.state (physical lab (U.frame (reach e U stop)) z).skip.guard (planned z).skip.guard := by
  let D := U.frame (reach e U stop)
  have run (τ : Ranks 31) (ht : τ ∈ onU D) (k) :
      (ordinaryOrder z k).run (value τ) = (call z (.ready z.ready) k).run (value τ) := by
    have gt : value τ z.ready.root > value τ z.held.win.root := ((onU_mem D τ).mp ht).2
    rw [ordinaryOrder,Staged.ordinary,greater_run,ite_eq_left gt]
    simp only [attach,partner,skip,ite_true,call]
  exact row lab e U (both D).2 _ (all_u D) ha hw rfl (Storage.code_on_cut e)
    run (bound_skip z) rfl

def face (z : Staged) (w b : Block) :=
  Heap.node z.ready.root .D (.seven w) (.seven b)

theorem orient_row {s : Sample} (hs : s.Nonempty) (Q : Word → Prop) [DecidablePred Q]
    (eq : s = choose (U.frame (reach e U stop)) Q)
    (ha : kind z.held.alt = 2) (hw : kind z.held.win = 2)
    {w b : Block} (a : Storage.Directed w) (m : Storage.Directed b) (pick : kind w = 2)
    (reached : ∀ τ ∈ s, ∀ k, (ordinaryOrder z k).run (value τ) =
      (call z (face z w b) k).run (value τ)) :
    Agree r31.state (observed lab (high s z.x z.ready.root) (bound_orient z w b))
      (prediction (kind w) (kind b)).guard := by
  let o := seven.dir (Boundary.sevenOf (kind w)) (Boundary.sevenOf (kind b))
  have repr : r15.state (read15 (face z w b)) o :=
    .l (.d (Storage.block_code w a) (Storage.block_code b m))
  have cost : orientPlan z w b = call z (face z w b) finish := by
    simp only [orientPlan,pick,ite_true,call,face]
  unfold prediction
  dsimp only
  rw [ite_eq_left pick]
  exact row lab e U hs Q eq ha hw rfl repr reached (bound_orient z w b) cost

theorem left_agree (ha : kind z.held.alt = 2) (hw : kind z.held.win = 2)
    (inspect : z.ready.code ≠ 18) (pick : kind z.ready.first = 2) :
    Agree r31.state (physical lab (U.frame (reach e U stop)) z).left.guard (planned z).left.guard := by
  let D := U.frame (reach e U stop)
  have a := Storage.built_sound e
  by_cases small : z.ready.code < 25
  · have lost := (unexposed _).mp small
    have pos := (unknown e U (reach e U stop) lost).1.exists_rank
    have run (τ : Ranks 31) (ht : τ ∈ selectL z (onU D)) (k) :
        (ordinaryOrder z k).run (value τ) =
          (call z (face z z.ready.first z.ready.other) k).run (value τ) := by
      have gt : value τ z.ready.root > value τ z.held.win.root :=
        ((onU_mem D τ).mp (mem_filter.mp ht).1).2
      have l : value τ z.ready.first.root > value τ z.ready.other.root := (mem_filter.mp ht).2
      rw [ordinaryOrder,Staged.ordinary,greater_run,ite_eq_left gt]
      simp only [attach,partner,ite_eq_right inspect,exposeReady,lost,Bool.false_eq_true,
        ite_false,greater_run,l,ite_true,pick,call,face]
    simp only [physical,small,ite_true]
    exact orient_row lab e U pos _ (left_eq U (reach e U stop)) ha hw a.1 a.2 pick run
  · have known : z.ready.known := by
      cases zc : z.ready.known
      · exact False.elim (small ((unexposed _).mpr zc))
      · rfl
    have run (τ : Ranks 31) (ht : τ ∈ onU D) (k) :
        (ordinaryOrder z k).run (value τ) =
          (call z (face z z.ready.first z.ready.other) k).run (value τ) := by
      have gt : value τ z.ready.root > value τ z.held.win.root := ((onU_mem D τ).mp ht).2
      rw [ordinaryOrder,Staged.ordinary,greater_run,ite_eq_left gt]
      simp only [attach,partner,ite_eq_right inspect,exposeReady,known,ite_true,pick,call,face]
    simp only [physical,ite_eq_right small]
    exact orient_row lab e U (both D).2 _ (all_u D) ha hw a.1 a.2 pick run

theorem right_agree (ha : kind z.held.alt = 2) (hw : kind z.held.win = 2)
    (inspect : z.ready.code ≠ 18) (small : z.ready.code < 25) (pick : kind z.ready.other = 2) :
    Agree r31.state (physical lab (U.frame (reach e U stop)) z).right.guard (planned z).right.guard := by
  let D := U.frame (reach e U stop)
  have a := Storage.built_sound e
  have lost := (unexposed _).mp small
  have pos := (unknown e U (reach e U stop) lost).2.exists_rank
  have run (τ : Ranks 31) (ht : τ ∈ selectR z (onU D)) (k) :
      (ordinaryOrder z k).run (value τ) =
        (call z (face z z.ready.other z.ready.first) k).run (value τ) := by
    have gt : value τ z.ready.root > value τ z.held.win.root :=
      ((onU_mem D τ).mp (mem_filter.mp ht).1).2
    have l : ¬value τ z.ready.first.root > value τ z.ready.other.root := (mem_filter.mp ht).2
    rw [ordinaryOrder,Staged.ordinary,greater_run,ite_eq_left gt]
    simp only [attach,partner,ite_eq_right inspect,exposeReady,lost,Bool.false_eq_true,
      ite_false,greater_run,ite_eq_right l,ite_true,pick,call,face]
  exact orient_row lab e U pos _ (right_eq U (reach e U stop)) ha hw a.2 a.1 pick run

end
end HeapBounds.HeldVisit.Posterior.UpperU
#print axioms HeapBounds.HeldVisit.Posterior.UpperU.row
#print axioms HeapBounds.HeldVisit.Posterior.UpperU.skip_agree
#print axioms HeapBounds.HeldVisit.Posterior.UpperU.left_agree
#print axioms HeapBounds.HeldVisit.Posterior.UpperU.right_agree
