import HeapBounds.HeldOrderMarks
import HeapBounds.SwapLaw

/-!
# The physical ready partner represents its canonical code

The comparison tree records the side it descended into first. The
transition table sorts a pair of unknown direction. The two states agree
under the swap relation proved stable under every lower visit kernel.
-/
namespace HeapBounds.HeldVisit.Storage
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Truncation.Concrete HeapBounds.Truncation.Concrete.Swap
open HeapBounds.OrdinaryFifteen (down7_spec fill7_spec)
open Encoding
noncomputable section

def Directed (a : Block) := a.known → a.first.known
def Sound (a : Ready) := Directed a.first ∧ Directed a.other

variable {v : Val} {k : Block → Prog}

theorem down_directed (x : ℕ) (a b : Triple)
    (hyp : ∀ t, Directed t → (k t).run v = .nil) :
    (OrdinaryFifteen.down7 x a b k).run v = .nil := by
  obtain ⟨t,e,out,_⟩ := down7_spec x a b k v
  rw [out]
  apply hyp
  have known : Directed (Inventory.Lower.Fifteen.Allocation.liftBlock v t) := by
    rw [e]
    simp only [descend,Directed]
    split_ifs <;> simp
  exact known

theorem seven_directed (a : SevenInput) (hyp : ∀ t, Directed t → (k t).run v = .nil) :
    (a.make k).run v = .nil := by
  rw [SevenInput.make,OrdinaryFifteen.fill7]
  obtain ⟨t,_,f,_⟩ := make3_spec _ _ _ _ v
  rw [f]
  obtain ⟨m,_,g,_⟩ := make3_spec _ _ _ _ v
  rw [g]
  exact test (down_directed _ _ _ hyp) (down_directed _ _ _ hyp)

theorem placed_sound (x : ℕ) (a b : Block) (s : Directed b) (g : Ready → Prog)
    (hyp : ∀ t, Sound t → (g t).run v = .nil) :
    (align7 x a (fun u => placeReady x a b u g)).run v = .nil := by
  have tail (d : Block) (hd : Directed d) : (placeReady x a b d g).run v = .nil := by
    unfold placeReady
    dsimp only
    split
    · exact test (hyp _ ⟨hd,s⟩) (hyp _ ⟨hd,s⟩)
    · exact hyp _ ⟨hd,s⟩
  unfold align7
  dsimp only
  split
  · exact down_directed _ _ _ tail
  · exact test (down_directed _ _ _ tail) (down_directed _ _ _ tail)

theorem ready_sound (a : ReadyInput) (g : Ready → Prog)
    (hyp : ∀ t, Sound t → (g t).run v = .nil) :
    (a.make g).run v = .nil := by
  apply seven_directed
  intro i si
  apply seven_directed
  intro j sj
  exact test (placed_sound _ i j sj _ hyp) (placed_sound _ j i si _ hyp)

theorem built_sound {i : Inventory31} {z : Staged} {h : Log} (e : Executes i.make v h z) :
    Sound z.ready := by
  classical
  let probe := fun a : Staged => Prog.pure (if Sound a.ready then .nil else leaf 0)
  obtain ⟨d,l,run,_⟩ := orientTwo_build i.a i.b v
  have ok : (i.make probe).run v = .nil := by
    rw [Inventory31.make,run.out]
    apply ready_sound
    intro t ht
    simp only [probe,ht,ite_true,Prog.run]
  rw [e.out] at ok
  by_contra ne
  simp [probe,ne,Prog.run,leaf] at ok

theorem block_code (t : Block) (h : Directed t) :
    r7.state (read7 (.seven t)) (Boundary.sevenOf (kind t)) := by
  cases m : t.known with
  | true =>
    have a := h m
    cases b : t.other.known <;>
      simp only [Heap.seven,Heap.triple,m,ite_true,a,b,Bool.false_eq_true,ite_false,kind]
    · exact .l (.d (.l rfl) (.r rfl))
    · exact .l (.d (.l rfl) (.l rfl))
  | false =>
    cases a : t.first.known <;> cases b : t.other.known <;>
      simp only [Heap.seven,Heap.triple,m,ite_true,a,b,Bool.false_eq_true,ite_false,kind]
    · exact .r (.u (.r rfl) (.r rfl))
    · exact .r (.u (.r rfl) (.l rfl))
    · exact .r (.rev (.l rfl) (.r rfl))
    · exact .r (.u (.l rfl) (.l rfl))

theorem ready_code (t : Ready) (ok : Sound t) :
    r15.state (read15 (.ready t)) (Boundary.code t.code) := by
  have i := block_code _ ok.1
  have j := block_code _ ok.2
  have c := Posterior.digits t
  unfold Boundary.code
  dsimp only
  cases m : t.known with
  | true =>
    have large : ¬t.code < 25 := by rw [Posterior.unexposed,m]; decide
    simp only [m,ite_true,Prod.mk.injEq] at c
    erw [ite_eq_right large,c.1,c.2,Heap.ready,m]
    exact .l (.d i j)
  | false =>
    have small := (Posterior.unexposed _).mpr m
    simp only [m,Bool.false_eq_true,ite_false,Prod.mk.injEq] at c
    erw [ite_eq_left small,c.1,c.2,Heap.ready,m]
    rcases le_total (kind t.first) (kind t.other) with h|h
    · rw [min_eq_left h,max_eq_right h]
      exact .r (.u i j)
    · rw [min_eq_right h,max_eq_left h]
      exact .r (.rev i j)

theorem code_on_cut {i : Inventory31} {z : Staged} {h : Log} (e : Executes i.make v h z) :
    r15.state (read15 (.ready z.ready)) (Boundary.code z.ready.code) :=
  ready_code _ (built_sound e)

theorem code13_sound {i : Inventory31} {z : Staged} {h : Log}
    (e : Executes i.make v h z) (c : z.ready.code = 13) :
    r15.state (read15 (.ready z.ready)) (Boundary.code 13) :=
  c ▸ code_on_cut e

theorem uu {x y} (q : r7.state x y) : Boundary.uu x = Boundary.uu y := by
  cases q with
  | l a => rfl
  | r a =>
    change r3.Plain _ _ at a
    cases a with
    | q _ _ => rfl
    | u l r | rev l r =>
      cases l <;> cases r <;> rfl

theorem r7_match {x y} (q : r7.state x y) : Boundary.r7 x = Boundary.r7 y := by
  cases q with
  | r a => rfl
  | l a =>
    change r3.Dir _ _ at a
    cases a with
    | e _ _ => rfl
    | d l _ => cases l <;> rfl

theorem r15_match {x y} (q : r7.Dir x y) : Boundary.r15 x = Boundary.r15 y := by
  cases q with
  | e _ _ => rfl
  | d l _ => exact r7_match l

theorem left_test {x y} (q : r31.state x y) :
    Boundary.left31 x = Boundary.left31 y := by
  cases q with
  | r _ => rfl
  | l a =>
    change r15.Dir _ _ at a
    cases a with
    | e _ _ => rfl
    | d l _ =>
      cases l with
      | l _ => rfl
      | r a =>
        change r7.Plain _ _ at a
        cases a with
        | q _ _ => rfl
        | u l r => exact congrArg₂ (· && ·) (uu l) (uu r)
        | rev l r =>
          exact (congrArg₂ (· && ·) (uu l) (uu r)).trans (Bool.and_comm _ _)

theorem right_test {x y} (q : r31.state x y) :
    Boundary.right31 x = Boundary.right31 y := by
  cases q with
  | r _ => rfl
  | l a =>
    change r15.Dir _ _ at a
    cases a with
    | e s _ => exact r15_match s
    | d l _ =>
      cases l with
      | r _ => rfl
      | l s => exact r15_match s

private theorem reflD7 (a : seven.Known) : r7.known a a := by
  change r3.Dir a a
  cases a with
  | d x y => exact .d (Pattern.exactState.mpr rfl) (Pattern.exactState.mpr rfl)
  | e _ x y => exact .e rfl (Pattern.exactState.mpr rfl)

private theorem refl7 (a : seven.S) : r7.state a a := by
  cases a with
  | inl x => exact .l (reflD7 x)
  | inr b =>
    apply Either.r
    change r3.Plain b b
    cases b with
    | u x y => exact .u (Pattern.exactState.mpr rfl) (Pattern.exactState.mpr rfl)
    | q _ y => exact .q rfl (Pattern.exactState.mpr rfl)

private theorem refl15 (a : fifteen.S) : r15.state a a := by
  cases a with
  | inl x =>
    apply Either.l
    change r7.Dir x x
    cases x with
    | d a b => exact .d (refl7 a) (refl7 b)
    | e _ i b => exact .e (reflD7 i) (refl7 b)
  | inr x =>
    apply Either.r
    change r7.Plain x x
    cases x with
    | u a b => exact .u (refl7 a) (refl7 b)
    | q t b => exact .q ⟨Pattern.exactState.mpr rfl,Pattern.exactState.mpr rfl⟩ (refl7 b)

private theorem reflD15 (s : fifteen.Known) : r15.known s s := by
  change r7.Dir s s
  cases s with
  | d a b => exact .d (refl7 a) (refl7 b)
  | e _ i b => exact .e (reflD7 i) (refl7 b)

theorem refl31 (s : thirtyOne.S) : r31.state s s := by
  cases s with
  | inl t =>
    apply Either.l
    change r15.Dir t t
    cases t with
    | d x y => exact .d (refl15 x) (refl15 y)
    | e _ i y => exact .e (reflD15 i) (refl15 y)
  | inr t =>
    apply Either.r
    change r15.Plain t t
    cases t with
    | u x y => exact .u (refl15 x) (refl15 y)
    | q i y => exact .q ⟨refl7 i.1,refl7 i.2⟩ (refl15 y)

/-- One paid T call is unaffected by the physical representation of
the ready partner, for every continuation invariant under plain swaps. -/
theorem t_invariant {x y : fifteen.S} (q : r15.state x y) :
    Agree r31.state (Boundary.Paid.tStep x) (Boundary.Paid.tStep y) := by
  unfold Boundary.Paid.tStep
  apply Agree.mix
  · apply (Agree.refl _).bind
    intro s t e
    subst t
    apply law31.vacant
    exact Pattern.Dir.e (reflD15 s) q
  · apply (Agree.refl _).bind
    intro s t e
    subst t
    exact law31.vacant _ (.d (refl15 s) q)

theorem u_invariant {a b : fifteen.Known} {x y : fifteen.S} (d : Bool)
    (s : r15.known a b) (q : r15.state x y) :
    Agree r31.state (Boundary.Paid.uStep a x d) (Boundary.Paid.uStep b y d) := by
  unfold Boundary.Paid.uStep
  dsimp only
  apply Agree.mix
  · apply ((law15.J d s).tests 1).bind
    intro i j u
    exact law31.vacant _ (.e u q)
  apply Agree.mix
  · apply ((law15.J d s).tests 1).bind
    intro i j u
    exact law31.vacant _ (.d q (.l u))
  · apply (law15.K d s).lift.bind
    intro i j u
    exact law31.vacant _ (.d q u)

variable {i : Inventory31} {z : Staged} {h : Log} {σ : Ranks 31}
    (lab : i.labels.Perm (List.range 31)) (e : Executes i.make (value σ) h z)
    (u : Prepared z h)

include e in
theorem t_on_cut :
    Agree r31.state (Boundary.Paid.tStep (read15 (.ready z.ready)))
      (Boundary.Paid.tStep (Boundary.code z.ready.code)) :=
  t_invariant (code_on_cut e)

include e in
theorem skipped_on_cut :
    Agree r31.state (Boundary.Paid.uStep Boundary.held (read15 (.ready z.ready)) true)
      (Boundary.Paid.uStep Boundary.held (Boundary.code z.ready.code) true) :=
  u_invariant true (reflD15 _) (code_on_cut e)

theorem equivalent_iff :
    Agree r31.state (actualStep lab (paths 31 (i.make stop) h) (cut_nonempty e))
      (Boundary.Paid.charged z.ready.code) ↔
    ∀ f, Related r31.state f f →
      (Posterior.physical lab (u.frame (reach e u stop)) z).diff
        (Posterior.planned z) z.ready.code f = 0 := by
  constructor
  · intro a f hf
    rw [← Posterior.discrepancy lab e u f,a hf,sub_self]
  · intro a f g q
    have eq : f = g := funext fun x => q (refl31 x)
    subst g
    exact sub_eq_zero.mp ((Posterior.discrepancy lab e u f).trans (a f q))

theorem left_prob :
    Related r31.state (Dist.indicator Boundary.left31) (Dist.indicator Boundary.left31) := by
  intro x y h
  unfold Dist.indicator
  rw [left_test h]

theorem right_prob :
    Related r31.state (Dist.indicator Boundary.right31) (Dist.indicator Boundary.right31) := by
  intro x y h
  unfold Dist.indicator
  rw [right_test h]

end
end HeapBounds.HeldVisit.Storage
#print axioms HeapBounds.HeldVisit.Storage.code_on_cut
#print axioms HeapBounds.HeldVisit.Storage.left_prob
#print axioms HeapBounds.HeldVisit.Storage.right_prob
#print axioms HeapBounds.HeldVisit.Storage.t_on_cut
#print axioms HeapBounds.HeldVisit.Storage.skipped_on_cut
#print axioms HeapBounds.HeldVisit.Storage.equivalent_iff
