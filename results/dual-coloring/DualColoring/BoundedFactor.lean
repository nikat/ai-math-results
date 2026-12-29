import DualColoring.BoundedProduct

/-!
# Compiling nonlinear substitution into two bounded folds

A first fold saves the head of the pending list, then computes a new array
for every remaining multiplier. A second fold applies the saved stages from
right to left. The loop state holds short lists of array handles. At each
stage the derivative and the product are shared across the following pass.
-/

namespace DualColoring.Uniform.Bounded
open Machine (Val Op Enc put)
open Square Convolution

private abbrev Entry := Nat × Vec
private abbrev State := Pending × Pending

private def first (l : Pending) : Entry := l[0]?.getD (0,#[])

/-- The saved list is in elimination order. The count guarantees that there
is a pending head at each iteration of a nonempty run. -/
private def eliminate (T : Ops) (z t : Nat) (_ : Nat) (st : State) : State :=
  let p := first st.2
  (st.1 ++ [p], st.2.tail.map fun q => (advance T z t p.1 p.2 q).val)

private def replay (T : Ops) (z t : Nat) (p : Entry) (X : Vec) : Vec :=
  (Uniform.stage T z t p.1 p.2 X).val

private theorem eliminate_size (T : Ops) (z t : Nat) (ps : Pending) (l : List Nat) :
    let out := l.foldr (eliminate T z t) ([], ps)
    out.1.length = l.length ∧ out.2.length ≤ ps.length := by
  induction l with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons i l ih =>
    obtain ⟨a,b⟩ := ih
    simp only [List.foldr_cons, eliminate, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_tail, a]
    exact ⟨trivial, Nat.le_trans (Nat.sub_le _ _) b⟩

private theorem replay_factor (T : Ops) (z t : Nat) (X : Vec)
    (ps saved : Pending) (n : Nat) (len : ps.length = n) :
    ((List.range n).foldr (eliminate T z t) (saved,ps)).1.foldr (replay T z t) X =
      saved.foldr (replay T z t) (Uniform.factor T z t X ps).val := by
  induction n generalizing ps saved with
  | zero =>
    have e := List.eq_nil_of_length_eq_zero len
    subst ps
    rw [Uniform.factor]
    rfl
  | succ n ih =>
    cases ps with
    | nil => simp at len
    | cons p ps =>
      obtain ⟨i,B⟩ := p
      let more := ps.map fun q => (advance T z t i B q).val
      have eq : more.length = n := (List.length_map _).trans (Nat.succ.inj len)
      rw [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
      change ((List.range n).foldr (eliminate T z t) (saved ++ [(i,B)],more)).1.foldr
        (replay T z t) X = _
      rw [ih _ _ eq, List.foldr_append, List.foldr_cons, List.foldr_nil, Uniform.factor]
      simp only [walk_val]
      rfl

private theorem factor_folds (T : Ops) (z t : Nat) (X : Vec) (ps : Pending) :
    (Uniform.factor T z t X ps).val =
      ((List.range ps.length).foldr (eliminate T z t) ([],ps)).1.foldr (replay T z t) X :=
  (replay_factor T z t X ps [] ps.length rfl).symm

namespace Real

variable {Γ : Ctx} {W : Γ.X → CodeField} {t i : Γ.X → Nat}
  {X B : Γ.X → Vec} {ps : Γ.X → Pending}

theorem unitVec (hw : P Γ W) (ht : P Γ t) (hk : ∀ x, t x ≤ Γ.k x) :
    D Γ (fun x => (Uniform.unitVec (W x).zero (W x).one (t x)).val) := by
  refine Real.tab ht hk (fun x s => tick 4 (if s = [] then (W x).one else (W x).zero)) ?_
  intro Δ p s hs _
  refine ((hs.length.beq (num Δ 0)).cond (hw.one.lift p) (hw.zero.lift p)).eq ?_
  intro y
  simp

private theorem get_derivative (hw : P Γ W) (ht : P Γ t) (hk : ∀ x, t x ≤ Γ.k x)
    (hi : P Γ i) (hx : P Γ X) :
    D Γ (fun x => (derivative (W x).zero (t x) (i x) (X x)).val) := by
  let bit := fun x => t x-1-i x
  have hj : P Γ bit := (ht.sub (num Γ 1)).sub hi
  refine Real.tab ht hk (fun x s => tick (64*(t x+1)^2)
    (if bit x ∈ s then (W x).zero else Uniform.read (X x) (Square.setBit (t x) (bit x) s))) ?_
  intro Δ p s hs valid
  have st : Small Γ t := (Small.n Γ).mono (fun x => Nat.le_trans (hk x) (Γ.hk x))
  have ss : Small Δ (fun y => (s y).length) := (st.lift p).mono fun y => mask_le (valid y)
  have key := Real.setBit (ht.lift p) (hj.lift p) hs (st.lift p) ss
  have val := (hx.lift p).read key ((st.lift p).mono fun y => mask_le (mem_setBit _ _ _))
  refine (((hj.lift p).mem hs ss).cond (hw.zero.lift p) val).eq ?_
  intro y
  simp only [decide_eq_true_eq, tick_val]

private theorem put_product (ht : P Γ t) (hk : ∀ x, t x ≤ Γ.k x)
    (hi : P Γ i) (hx : P Γ X) (hb : P Γ B) :
    D Γ (fun x => (scatter (t x) (i x) (X x) (B x)).val) := by
  let bit := fun x => t x-1-i x
  have hj : P Γ bit := (ht.sub (num Γ 1)).sub hi
  refine Real.tab ht hk (fun x s => tick (64*(t x+1)^2)
    (if bit x ∈ s then Uniform.read (B x) (s.erase (bit x)) else Uniform.read (X x) s)) ?_
  intro Δ p s hs valid
  have st : Small Γ t := (Small.n Γ).mono (fun x => Nat.le_trans (hk x) (Γ.hk x))
  have ss : Small Δ (fun y => (s y).length) := (st.lift p).mono fun y => mask_le (valid y)
  have key := hs.erase (hj.lift p) ss
  have val := (hb.lift p).read key (ss.mono fun _ => List.erase_sublist.length_le)
  refine (((hj.lift p).mem hs ss).cond val ((hx.lift p).read hs ss)).eq ?_
  intro y
  simp only [decide_eq_true_eq, tick_val]

theorem stage (hw : P Γ W) (ht : P Γ t) (hk : ∀ x, t x ≤ Γ.k x)
    (hi : P Γ i) (hb : P Γ B) (hx : P Γ X) :
    D Γ (fun x => (Uniform.stage (direct (W x)).tab (W x).zero (t x) (i x) (B x) (X x)).val) := by
  refine Real.share (get_derivative hw ht hk hi hx) ?_
  intro Δ p d
  have kh : ∀ y, t (p.get y) ≤ Δ.k y := fun y => by rw [p.k]; exact hk _
  refine Real.share (Real.product (hw.lift p) (ht.lift p) kh (hb.lift p) d) ?_
  intro Θ q b
  exact put_product ((ht.lift p).lift q) (fun y => by rw [q.k]; exact kh _)
    ((hi.lift p).lift q) ((hx.lift p).lift q) b

private theorem remaining (hp : P Γ ps) (hlen : Small Γ (fun x => (ps x).length)) :
    P Γ (fun x => (ps x).tail) := by
  refine Real.build (hp.length.sub (num Γ 1)) (hlen.mono (fun _ => Nat.sub_le _ _))
    (fun x => (ps x).tail) (fun _ => List.length_tail) ?_
  intro Δ p _ hi valid
  refine ((hp.lift p).atIndex (hi.add (num Δ 1) ((hlen.lift p).mono (fun y => by
    have h := valid y; rw [List.length_tail] at h; omega))) ?_).eq ?_
  · intro y
    have h := valid y
    rw [List.length_tail] at h
    omega
  · intro y
    rw [List.getElem_tail]

private theorem eliminate_step {st : Γ.X → State} (hw : P Γ W) (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) (hs : P Γ st)
    (s₁ : Small Γ (fun x => (st x).1.length))
    (s₂ : Small Γ (fun x => (st x).2.length)) :
    D Γ (fun x => eliminate (direct (W x)).tab (W x).zero (t x) 0 (st x)) := by
  have head : P Γ (fun x => first (st x).2) :=
    hs.snd.atD (num Γ 0) ((num Γ 0).pair (empty Γ))
  have more := head.cons (nil Γ) (Small.const Γ 0)
  have saved := hs.fst.append more s₁ (Small.const Γ 1)
  refine saved.big.pair ?_
  have tail := remaining hs.snd s₂
  have len : Small Γ (fun x => (st x).2.tail.length) :=
    s₂.mono fun _ => by rw [List.length_tail]; exact Nat.sub_le _ _
  refine Real.map tail len (fun x q =>
    (advance (direct (W x)).tab (W x).zero (t x)
      (first (st x).2).1 (first (st x).2).2 q).val) ?_
  intro Δ p _ hq _
  exact hq.fst.big.pair (Real.stage (hw.lift p) (ht.lift p)
    (fun y => by rw [p.k]; exact hk _) (head.fst.lift p) (head.snd.lift p) hq.snd)

private def saved (W : CodeField) (t : Nat) (ps : Pending) : Pending :=
  ((List.range ps.length).foldr (eliminate (direct W).tab W.zero t) ([],ps)).1

private theorem saved_length (W : CodeField) (t : Nat) (ps : Pending) :
    (saved W t ps).length = ps.length :=
  (eliminate_size (direct W).tab W.zero t ps (List.range ps.length)).1.trans List.length_range

private theorem compute_saved (hw : P Γ W) (ht : P Γ t)
    (hk : ∀ x, t x ≤ Γ.k x) (hp : P Γ ps) (hlen : Small Γ (fun x => (ps x).length)) :
    D Γ (fun x => saved (W x) (t x) (ps x)) := by
  have steps := hp.length.range hlen
  have n : Small Γ (fun x => (List.range (ps x).length).length) :=
    hlen.mono (fun _ => Nat.le_of_eq List.length_range)
  have initial := ((nil Γ (α := Entry)).pair hp).big
  unfold saved
  apply Real.fst
  refine Real.foldrSuffix steps n initial
    (fun x => eliminate (direct (W x)).tab (W x).zero (t x)) ?_
  intro Δ p _ state _ hs _ bound
  have sz₁ : Small Δ (fun y => (state y).1.length) := by
    refine (n.lift p).mono ?_
    intro y
    obtain ⟨us,le,e⟩ := bound y
    rw [e]
    exact Nat.le_trans (Nat.le_of_eq (eliminate_size _ _ _ _ _).1) le
  have sz₂ : Small Δ (fun y => (state y).2.length) := by
    refine (hlen.lift p).mono ?_
    intro y
    obtain ⟨us,_,e⟩ := bound y
    rw [e]
    exact (eliminate_size _ _ _ _ _).2
  exact eliminate_step (hw.lift p) (ht.lift p)
    (fun y => by rw [p.k]; exact hk _) hs sz₁ sz₂

/-- Compile the preparation and replay of simultaneous substitution. The
length bound is polynomial, while each saved multiplier may be dense. -/
theorem factor (hw : P Γ W) (ht : P Γ t) (hk : ∀ x, t x ≤ Γ.k x)
    (hx : P Γ X) (hp : P Γ ps) (hlen : Small Γ (fun x => (ps x).length)) :
    D Γ (fun x => (Uniform.factor (direct (W x)).tab (W x).zero (t x) (X x) (ps x)).val) := by
  simp only [factor_folds]
  refine Real.share (compute_saved hw ht hk hp hlen) ?_
  intro Δ p ready
  have sz : Small Δ (fun y => (saved (W (p.get y)) (t (p.get y)) (ps (p.get y))).length) :=
    (hlen.lift p).mono (fun _ => Nat.le_of_eq (saved_length _ _ _))
  refine Real.foldr ready sz (hx.lift p).big
    (fun y => replay (direct (W (p.get y))).tab (W (p.get y)).zero (t (p.get y))) ?_
  intro Θ q _ _ he hy _
  exact Real.stage ((hw.lift p).lift q) ((ht.lift p).lift q)
    (fun z => by rw [q.k, p.k]; exact hk _) he.fst he.snd hy

end Real
end DualColoring.Uniform.Bounded
