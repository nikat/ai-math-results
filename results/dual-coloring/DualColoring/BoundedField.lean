import DualColoring.BoundedCore

/-!
# Polynomial programs for generating the field tables

Each round of the tower is a pair of indexed array builds. The new
order is set to zero when the tower has reached its target, so even
eager evaluation of both branches of the conditional builds no entries
in an idle round. A fold invariant bounds the order even after the
last squaring. Every arithmetic table entry, including the default
value of an out-of-bounds read, is bounded by this order.
-/

namespace DualColoring.Uniform.Bounded
open RAM.Word

private def rebuild (W : CodeField) (r : Nat) : CodeField :=
  let q := W.tab.q
  let both := fill W (r*r)
  ⟨⟨r, both.add, both.mul⟩, address q W.zero W.zero,
    address q W.one W.zero, address q W.zero W.d⟩

private def advance (m : Nat) (W : CodeField) : CodeField :=
  if W.tab.q < m then (grow W).1 else W

private theorem climb_fold (m k : Nat) (W : CodeField) :
    (climb m k W).1 = (List.range k).foldr (fun _ => advance m) W := by
  induction k generalizing W with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.foldr_append,List.foldr_cons,List.foldr_nil,← ih,climb,advance]
    by_cases h : W.tab.q < m
    · rw [if_pos h,if_pos h]
    · rw [if_neg h,if_neg h]
      cases k <;> simp [climb,h]

private theorem targetBound (n : Nat) : 128 * (n + 1) ≤ (n + 2)^8 := by
  rw [Nat.pow_succ]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) 7) (by omega)

/-- A uniform cap for the field order, including the last squaring. -/
theorem Small.generatedOrder (Γ : Ctx) :
    Small Γ (fun x => (Uniform.generate (Γ.n x)).1.tab.q) := by
  refine ⟨16,fun x => ?_⟩
  simp only [generate_order]
  refine Nat.le_trans (Binary.sample_bounds _).2 ?_
  rw [show 16 = 8 * 2 by rfl,Nat.pow_mul]
  exact Nat.pow_le_pow_left (targetBound _) _

private def Valid (W : CodeField) : Prop :=
  ∃ S : Binary.Supply, W = represent S

private theorem Valid.lookup_le {W : CodeField} (h : Valid W) (b : Bool) (i j : Nat) :
    Uniform.alu (direct W).tab b i j ≤ W.tab.q := by
  obtain ⟨S,rfl⟩ := h
  change (table (tables S) b)[address (tables S).q i j]?.getD 0 ≤ S.values.length
  cases e : (table (tables S) b)[address (tables S).q i j]? with
  | none => exact Nat.zero_le _
  | some a => exact Nat.le_of_lt (table_lt S b (Array.mem_of_getElem? e))

private theorem Valid.codes {W : CodeField} (h : Valid W) :
    W.zero ≤ W.tab.q ∧ W.one ≤ W.tab.q ∧ W.d ≤ W.tab.q := by
  obtain ⟨S,rfl⟩ := h
  exact ⟨Nat.le_of_lt (enc_lt S 0), Nat.le_of_lt (enc_lt S 1),
    Nat.le_of_lt (enc_lt S S.param.d)⟩

private theorem advance_inv {W : CodeField} {m : Nat}
    (h : Valid W ∧ W.tab.q ≤ 2 + m*m) :
    Valid (advance m W) ∧ (advance m W).tab.q ≤ 2 + m*m := by
  unfold advance
  split
  · next lt =>
    constructor
    · obtain ⟨S,rfl⟩ := h.1
      exact ⟨Binary.extend S, congrArg Prod.fst (grow_eq S)⟩
    · exact Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt lt) (Nat.le_of_lt lt))
        (Nat.le_add_left _ _)
  · exact h

namespace Real
variable {Γ : Ctx} {W : Γ.X → CodeField} {m r i j : Γ.X → Nat}

private theorem initList (Γ : Ctx) (xs : List Nat) : P Γ (fun _ => xs) := by
  induction xs with
  | nil => exact nil Γ
  | cons x xs ih => exact (num Γ x).cons ih (Small.const Γ xs.length)

private theorem seedReady (Γ : Ctx) : P Γ (fun _ => seed) :=
  (((num Γ 2).pair (num Γ 0)).pair ((num Γ 1).pair (num Γ 1))).pair
    ((initList Γ [0,1,1,0]).toArray.pair (initList Γ [0,0,0,1]).toArray)

private theorem pack (hw : P Γ W) (sq : Small Γ (fun x => (W x).tab.q))
    (hi : P Γ i) (hj : P Γ j)
    (li : ∀ x, i x ≤ (W x).tab.q) (lj : ∀ x, j x ≤ (W x).tab.q) :
    P Γ (fun x => address (W x).tab.q (i x) (j x)) :=
  let prod := sq.mul (sq.mono li)
  hj.add (hw.order.mul hi prod) ((sq.mono lj).add prod)

private theorem cellReady (hw : P Γ W) (sq : Small Γ (fun x => (W x).tab.q))
    (rep : ∀ x, Valid (W x)) (hi : P Γ i) (hj : P Γ j) :
    P Γ (fun x => cell (W x) (i x) (j x)) := by
  have q := hw.order
  have d := hw.unpackField.fst.snd.snd
  have u := hi.div q
  have v := hi.mod q
  have s := hj.div q
  have t := hj.mod q
  have add := bool Γ false
  have mul := bool Γ true
  have h := hw.alu mul v t
  have a := hw.alu add u s
  have b := hw.alu add v t
  have c := hw.alu add (hw.alu mul u s) (hw.alu mul d h)
  have e := hw.alu add (hw.alu add (hw.alu mul u t) (hw.alu mul v s)) h
  exact (pack hw sq a b (fun x => (rep x).lookup_le _ _ _) (fun x => (rep x).lookup_le _ _ _)).pair
    (pack hw sq c e (fun x => (rep x).lookup_le _ _ _) (fun x => (rep x).lookup_le _ _ _))

private theorem entryReady (hw : P Γ W) (sq : Small Γ (fun x => (W x).tab.q))
    (rep : ∀ x, Valid (W x)) (hi : P Γ i) :
    P Γ (fun x => entry (W x) (i x)) :=
  let r := hw.order.mul hw.order (sq.mul sq)
  cellReady hw sq rep (hi.div r) (hi.mod r)

private theorem arrayReady (hr : P Γ r) (sr : Small Γ r) (f : Γ.X → Nat → Nat)
    (body : ∀ (Δ : Ctx) (p : Ext Δ Γ) (k : Δ.X → Nat), P Δ k →
      P Δ (fun y => f (p.get y) (k y))) :
    P Γ (fun x => Array.ofFn (fun k : Fin (r x) => f x k.val)) := by
  change P Γ (fun x => (Array.ofFn (fun k : Fin (r x) => f x k.val)).toList)
  refine hr.build sr _ (fun _ => by simp) ?_
  intro Δ p k hk _
  exact (body Δ p k hk).eq (fun _ => by simp)

private theorem rebuildReady (hw : P Γ W) (sq : Small Γ (fun x => (W x).tab.q))
    (rep : ∀ x, Valid (W x)) (hr : P Γ r) (sr : Small Γ r) :
    P Γ (fun x => rebuild (W x) (r x)) := by
  have size := hr.mul hr (sr.mul sr)
  have bound := sr.mul sr
  have a := arrayReady size bound (fun x k => (entry (W x) k).1)
    (fun _ p _ hk => (entryReady (hw.lift p) (sq.lift p) (fun y => rep (p.get y)) hk).fst)
  have b := arrayReady size bound (fun x k => (entry (W x) k).2)
    (fun _ p _ hk => (entryReady (hw.lift p) (sq.lift p) (fun y => rep (p.get y)) hk).snd)
  have zle := fun x => (rep x).codes.1
  have z := pack hw sq hw.zero hw.zero zle zle
  have o := pack hw sq hw.one hw.zero (fun x => (rep x).codes.2.1) zle
  have d := pack hw sq hw.zero hw.unpackField.fst.snd.snd zle (fun x => (rep x).codes.2.2)
  simp only [rebuild,fill_eq]
  exact ((hr.pair z).pair (o.pair d)).pair (a.pair b)

private theorem advanceReady (hm : P Γ m) (sm : Small Γ m) (hw : P Γ W)
    (sq : Small Γ (fun x => (W x).tab.q)) (rep : ∀ x, Valid (W x)) :
    P Γ (fun x => advance (m x) (W x)) := by
  have test := hw.order.lt hm
  let r := fun x => if decide ((W x).tab.q < m x) then (W x).tab.q * (W x).tab.q else 0
  have hr : P Γ r := test.cond (hw.order.mul hw.order (sq.mul sq)) (num Γ 0)
  have sr : Small Γ r := by
    refine (sm.mul sm).mono ?_
    intro x
    unfold r
    split
    · next h =>
      have le := Nat.le_of_lt (of_decide_eq_true h)
      exact Nat.mul_le_mul le le
    · exact Nat.zero_le _
  refine (test.cond (rebuildReady hw sq rep hr sr) hw).eq fun x => ?_
  by_cases h : (W x).tab.q < m x
  · simp only [r,h,decide_true,↓reduceIte,advance]
    rfl
  · simp [advance,h]

private theorem climbReady (hm : P Γ m) (sm : Small Γ m) :
    P Γ (fun x => (climb (m x) (m x) seed).1) := by
  simp only [climb_fold]
  refine (hm.range sm).foldrInv (sm.mono (fun _ => by simp)) (seedReady Γ)
    (fun x W => Valid W ∧ W.tab.q ≤ 2 + m x * m x)
    (fun _ => ⟨⟨Binary.start,seed_eq⟩,Nat.le_add_right _ _⟩)
    (fun x _ => advance (m x)) (fun _ _ _ _ inv => advance_inv inv) ?_
  intro Δ p _ _ _ hw _ inv
  have bound := ((Small.const Γ 2).add (sm.mul sm)).lift p
  exact advanceReady (hm.lift p) (sm.lift p) hw
    (bound.mono (fun y => (inv y).2)) (fun y => (inv y).1)

/-- The input order suffices to construct the arithmetic tables and
the three distinguished field codes by a fixed polynomial program. -/
theorem generate (hn : P Γ Γ.n) :
    P Γ (fun x => (Uniform.generate (Γ.n x)).1) :=
  let target : Small Γ (fun x => (Γ.n x + 1) * 128) :=
    ⟨8,fun x => by simpa only [Nat.mul_comm] using targetBound (Γ.n x)⟩
  climbReady ((hn.add (num Γ 1) (Small.n Γ).succ).mul (num Γ 128) target) target

end Real
end DualColoring.Uniform.Bounded
