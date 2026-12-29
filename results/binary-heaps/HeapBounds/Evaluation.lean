import HeapBounds.Contraction

/-! The exact coordinate of the integer routing table evaluates a
continuation price by iterating the one-parent operator. -/
namespace HeapBounds.Truncation.Routing
open Finset
noncomputable section

def bill {α : Type} (p : α → ℝ) (t : Table α) : ℝ :=
  (t.map (fun e => e.2.mass * p e.1)).sum

theorem bill_cons {α : Type} (p : α → ℝ) (e : α × Cell) (t : Table α) :
    bill p (e :: t) = e.2.mass * p e.1 + bill p t := by simp [bill]

theorem bill_insert {α : Type} [DecidableEq α] (p : α → ℝ)
    (e : α × Cell) (t : Table α) :
    bill p (insertCell e t) = e.2.mass * p e.1 + bill p t := by
  induction t with
  | nil => simp [insertCell,bill]
  | cons h t ih =>
    rw [insertCell]
    split
    · rename_i eq
      rw [bill_cons, bill_cons, eq]
      dsimp only [combine]
      ring
    · rw [bill_cons,ih,bill_cons]
      ring

theorem bill_collect {α : Type} [DecidableEq α] (p : α → ℝ) (t : Table α) :
    bill p (collect t) = bill p t := by
  induction t with
  | nil => rfl
  | cons h t ih =>
    change bill p (insertCell h (collect t)) = _
    rw [bill_insert, ih, bill_cons]

theorem bill_flat {α β : Type} (p : β → ℝ) (q : α → ℝ) (t : Table α)
    (f : α × Cell → Table β) (eq : ∀ e, bill p (f e) = e.2.mass * q e.1) :
    bill p (t.flatMap f) = bill q t := by
  induction t with
  | nil => rfl
  | cons h t ih =>
    have app (a b : Table β) : bill p (a ++ b) = bill p a + bill p b := by
      simp [bill]
    rw [List.flatMap_cons,app,eq,ih,bill_cons]

theorem bill_moves (p : Law) (m : ℕ) (a : Bool) (e : State × Cell) :
    bill p (moves m a e) = e.2.mass * next m a p e.1 := by
  cases a
  · simp [bill,moves,next,ph,pl,splitCell]
    ring
  · simp [bill,moves,next]

theorem bill_read (p : Law) (m : ℕ) (w : Word) (t : Table State) :
    bill p (readWord m w t) = bill (scan m w p) t := by
  induction w generalizing t with
  | nil => rfl
  | cons a w ih =>
    rw [readWord,ih,bill_collect,scan]
    exact bill_flat _ _ _ _ (bill_moves _ _ _)

theorem bill_one (p : Pay) (m len : ℕ) (e : Word × Cell) :
    bill p (oneWord m len e) = e.2.mass * route m p e.1 := by
  have close (t : Table State) :
      bill p (t.map (closeWord len)) = bill (fun z : State => p z.2) t := by
    simp [bill,Function.comp_def,closeWord,prune]
  unfold oneWord
  dsimp only
  rw [close,bill_read]
  simp only [route,bill,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    splitCell,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem bill_descend (p : Pay) (k d : ℕ) (t : Table Word) :
    bill p (descend k d t) = bill (iter k p d) t := by
  induction d generalizing t with
  | zero => rfl
  | succ d ih =>
    rw [descend]
    dsimp only
    rw [ih,bill_collect,iter]
    exact bill_flat _ _ _ _ (bill_one _ _ _)

theorem exact_run (p : Pay) (k digits : ℕ) :
    bill p (run k digits) = iter k p (50-k) [] := by
  have hf (t : Table Word) :
      bill p (t.map (finalCut digits)) = bill p t := by
    simp [bill,Function.comp_def,finalCut,prune]
  unfold run
  rw [hf,bill_descend]
  simp [bill,initial]

def Tally.observed {k digits : ℕ} {d : ℝ} (t : Tally k digits d) (p : Pay) :
    Fin t.grid.size → ℝ := fun i => p (t.rows.get i).1

theorem Tally.exact {k digits : ℕ} {d : ℝ} (t : Tally k digits d) (p : Pay) :
    t.grid.value (t.observed p) = iter k p (50-k) [] := by
  change (∑ i : Fin t.rows.length,
    (t.rows.get i).2.mass * p (t.rows.get i).1) = _
  rw [sum_indexed t.rows (fun r => r.2.mass * p r.1)]
  change bill p t.rows = _
  rw [t.source,exact_run]

end
end HeapBounds.Truncation.Routing
