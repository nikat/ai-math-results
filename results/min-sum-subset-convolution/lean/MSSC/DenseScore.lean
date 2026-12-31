import MSSC.JointStage

/-!
Score a completed trial from dense per-cell counts. Index zero denotes
the current map. Only its moving matches have to be reported explicitly.
For each later map the calculation uses that map's own kernel.

The hypotheses in DenseCorrect relate the dense outputs and reports to
the actual event pools. This module proves the arithmetic of recovery
and the resulting score identity, conditional on those count identities.
-/
namespace MSSC.Joint
open Select

/-- Observable data for one cell, including closed cells. -/
structure DenseRow where
  isOpen : Bool
  reported : Nat
  kernel : Nat → Nat
  dense : Nat → Nat

def DenseRow.genuine (r : DenseRow) : Nat :=
  (r.dense 0 - r.reported) / r.kernel 0

def DenseRow.moving (r : DenseRow) (i : Nat) : Nat :=
  r.dense i - r.kernel i * r.genuine

/-- The same genuine count C is used for all maps through index last.
The moving count M i includes address multiplicities for map i. -/
structure DenseRow.Exact (r : DenseRow) (last C : Nat) (M : Nat → Nat) : Prop where
  positive : ∀ i ≤ last, 0 < r.kernel i
  factor : ∀ i ≤ last, r.dense i = r.kernel i * C + M i
  report : r.reported = M 0

variable {r : DenseRow} {last C : Nat} {M : Nat → Nat}

theorem DenseRow.Exact.divides (h : r.Exact last C M) :
    r.kernel 0 ∣ r.dense 0 - r.reported := by
  rw [h.report, h.factor 0 (Nat.zero_le _), Nat.add_sub_cancel]
  exact Nat.dvd_mul_right ..

theorem DenseRow.Exact.genuine_eq (h : r.Exact last C M) : r.genuine = C := by
  rw [genuine, h.report, h.factor 0 (Nat.zero_le _), Nat.add_sub_cancel]
  exact Nat.mul_div_cancel_left _ (h.positive 0 (Nat.zero_le _))

theorem DenseRow.Exact.moving_eq (h : r.Exact last C M) (i : Nat) (hi : i ≤ last) :
    r.moving i = M i := by
  rw [moving, h.genuine_eq, h.factor i hi, Nat.add_sub_cancel_left]

variable {α : Type}

/-- Only the genuine term is restricted to cells still open. -/
def openCount (cells : List α) (row : α → DenseRow) : Nat :=
  (cells.map fun x => if (row x).isOpen then (row x).genuine else 0).sum

def movingCount (cells : List α) (row : α → DenseRow) (i : Nat) : Nat :=
  (cells.map fun x => (row x).moving i).sum

/-- Use positions in the list so that even two maps with identical
pools can have different kernel data. -/
def movingWeights (D : Nat) (counts : Nat → Nat) : List Pool → Nat → Nat
  | [], _ => 0
  | P :: ps, i => counts i * (D / den P) + movingWeights D counts ps (i+1)

def denseScore (D : Nat) (g P : Pool) (rest : List Pool)
    (cells : List α) (row : α → DenseRow) : Nat :=
  openCount cells row * (D / den g) +
    movingWeights D (movingCount cells row) (P :: rest) 0

/-- The witness functions cuts and moves describe the actual passing
counts per cell. Neither is an argument of the executable denseScore.
The two pool equalities specify how the trial events are grouped. -/
structure DenseCorrect (p : Nat) (c : Choice) (g P : Pool) (rest : List Pool)
    (cells : List α) (row : α → DenseRow) (cuts : α → Nat) (moves : α → Nat → Nat) : Prop where
  exactRow : ∀ x ∈ cells, (row x).Exact rest.length (cuts x) (moves x)
  genuine : (applyDigit p c g).events.length =
    (cells.map fun x => if (row x).isOpen then cuts x else 0).sum
  moving : ∀ i (hi : i < (P :: rest).length),
    (applyDigit p c (P :: rest)[i]).events.length = (cells.map fun x => moves x i).sum

variable {p : Nat} {c : Choice} {g P : Pool} {rest : List Pool}
  {cells : List α} {row : α → DenseRow} {cuts : α → Nat} {moves : α → Nat → Nat}

theorem DenseCorrect.open_eq (h : DenseCorrect p c g P rest cells row cuts moves) :
    (applyDigit p c g).events.length = openCount cells row := by
  rw [h.genuine, openCount]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  rw [(h.exactRow x hx).genuine_eq]

theorem DenseCorrect.moving_eq (h : DenseCorrect p c g P rest cells row cuts moves)
    (i : Nat) (hi : i < (P :: rest).length) :
    (applyDigit p c (P :: rest)[i]).events.length = movingCount cells row i := by
  rw [h.moving i hi, movingCount]
  apply congrArg List.sum
  apply List.map_congr_left
  intro x hx
  exact ((h.exactRow x hx).moving_eq i (Nat.le_of_lt_succ hi)).symm

/-- The report cap can be tested using the current reports alone. -/
theorem DenseCorrect.allowed_eq (h : DenseCorrect p c g P rest cells row cuts moves)
    (A m : Nat) :
    allowed A m p P c = decide (m * (cells.map fun x => (row x).reported).sum ≤ A * P.cap) := by
  have current := h.moving 0 (by simp)
  rw [List.getElem_cons_zero] at current
  have reports : (cells.map fun x => (row x).reported) = (cells.map fun x => moves x 0) :=
    List.map_congr_left fun x hx => (h.exactRow x hx).report
  simp only [allowed, current, reports]

private theorem screened_weights (D : Nat) (counts : Nat → Nat) (ps : List Pool) (i : Nat)
    (h : ∀ j (hj : j < ps.length),
      (applyDigit p c ps[j]).events.length = counts (i+j)) :
    mass D (screen p c ps) = movingWeights D counts ps i := by
  induction ps generalizing i with
  | nil => rfl
  | cons Q qs ih =>
    have first := h 0 (by simp)
    rw [List.getElem_cons_zero, Nat.add_zero] at first
    have tail : ∀ j (hj : j < qs.length),
        (applyDigit p c qs[j]).events.length = counts (i+1+j) := by
      intro j hj
      simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using
        h (j+1) (Nat.succ_lt_succ hj)
    change mass D (applyDigit p c Q :: screen p c qs) = _
    rw [mass_cons, first, ih (i+1) tail, movingWeights]
    rfl

/-- The computed integer objective equals the full visible score,
including all zero-residual genuine events in the open cells. -/
theorem denseScore_eq (D : Nat) (h : DenseCorrect p c g P rest cells row cuts moves) :
    score p (flatten D (g :: P :: rest)) c = denseScore D g P rest cells row := by
  rw [← mass_screen]
  change mass D (applyDigit p c g :: screen p c (P :: rest)) = _
  rw [mass_cons, h.open_eq, screened_weights D (movingCount cells row) _ 0
    (fun i hi => by rw [Nat.zero_add]; exact h.moving_eq i hi)]
  rfl

private theorem best_congr (cs : List Choice) (f g : Choice → Nat)
    (h : ∀ c ∈ cs, f c = g c) : best f cs = best g cs := by
  cases cs with
  | nil => rfl
  | cons a cs =>
    simp only [best]
    induction cs generalizing a with
    | nil => rfl
    | cons b cs ih =>
      have ha := h a List.mem_cons_self
      have hb := h b (by simp)
      rw [List.foldl_cons, List.foldl_cons, ha, hb]
      apply ih
      intro c hc
      rcases List.mem_cons.mp hc with eq|mem
      · subst c
        split <;> assumption
      · exact h c (by simp [mem])

/-- Only the current map's events are inspected by the cap check.
After that check the objective uses the capacities and the supplied rows. -/
def denseChoice (D B A m p : Nat) (g P : Pool) (rest : List Pool)
    (cells : List α) (rows : Choice → α → DenseRow) : Choice :=
  best (fun c => denseScore D g P rest cells (rows c))
    ((choices p B).filter (allowed A m p P))

/-- No dense outputs are required for an aborted trial. Identical
scores on completed trials preserve the selector's tie breaking. -/
theorem denseChoice_eq (D B A m : Nat) (rows : Choice → α → DenseRow)
    (h : ∀ c ∈ choices p B, allowed A m p P c = true →
      ∃ cuts moves, DenseCorrect p c g P rest cells (rows c) cuts moves) :
    denseChoice D B A m p g P rest cells rows = choose D B A m p g P rest := by
  unfold denseChoice choose
  apply best_congr
  intro c hc
  obtain ⟨mem,pass⟩ := List.mem_filter.mp hc
  obtain ⟨cuts,moves,ok⟩ := h c mem pass
  exact (denseScore_eq D ok).symm

end MSSC.Joint
