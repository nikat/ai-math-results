import HeapBounds.Raw

/-!
A pure natural-number evaluator for the integer coordinate of the routing
law. Projection removes zero entries. This need not preserve the order of
the collected list, so the invariant is a permutation of whole positive
rows, not just equality of the grand totals.
-/
namespace HeapBounds.Truncation.Routing.Sparse

abbrev Rows (α : Type) := List (α × ℕ)

def keep {α} (t : Rows α) : Rows α := t.filter fun e => e.2 != 0

def put {α} [DecidableEq α] (e : α × ℕ) : Rows α → Rows α
  | [] => [e]
  | y :: ys => if e.1 = y.1 then (y.1,e.2+y.2) :: ys else y :: put e ys

def gather {α} [DecidableEq α] (t : Rows α) := t.foldr put []
def packed {α} [DecidableEq α] (t : Rows α) := keep (gather t)

def natRow {α} (e : α × Cell) : α × ℕ := (e.1,e.2.units)
def strip {α} (t : Table α) : Rows α := t.map natRow
def project {α} (t : Table α) : Rows α := keep (strip t)

def hist {α} [DecidableEq α] (i : α) (t : Rows α) :=
  (t.map fun e => if e.1 = i then e.2 else 0).sum

section
variable {α : Type} [DecidableEq α]

theorem strip_put (e : α × Cell) (t : Table α) :
    strip (insertCell e t) = put (natRow e) (strip t) := by
  induction t with
  | nil => rfl
  | cons y ys ih =>
    rw [insertCell]
    change _ = put _ (natRow y :: strip ys)
    rw [put]
    by_cases h : e.1 = y.1
    · rw [ite_eq_left h,ite_eq_left (show (natRow e).1 = (natRow y).1 from h)]
      rfl
    · rw [ite_eq_right h,ite_eq_right (show (natRow e).1 ≠ (natRow y).1 from h)]
      exact congrArg (natRow y :: ·) ih

theorem strip_collect (t : Table α) : strip (collect t) = gather (strip t) := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    change strip (insertCell e (collect t)) = put (natRow e) (gather (strip t))
    rw [strip_put,ih]

theorem hist_keep (i : α) (t : Rows α) : hist i (keep t) = hist i t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    by_cases h : e.2 = 0 <;> simp [hist,keep,h] at ih ⊢ <;> exact ih

theorem hist_put (i : α) (e : α × ℕ) (t : Rows α) :
    hist i (put e t) = (if e.1 = i then e.2 else 0) + hist i t := by
  induction t with
  | nil => simp [hist,put]
  | cons y t ih =>
    rw [put]
    split
    · rename_i eq
      by_cases h : y.1 = i <;> simp [hist,eq,h,add_assoc]
    · simp only [hist,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      omega

theorem hist_gather (i : α) (t : Rows α) : hist i (gather t) = hist i t := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    change hist i (put e (gather t)) = _
    rw [hist_put,ih]
    rfl

theorem keys_put (i : α) (e : α × ℕ) (t : Rows α) :
    i ∈ (put e t).map Prod.fst ↔ i = e.1 ∨ i ∈ t.map Prod.fst := by
  induction t with
  | nil => simp [put]
  | cons y ys ih =>
    rw [put]
    split
    · rename_i eq
      simp [eq]
    · simp only [List.map_cons,List.mem_cons,ih]
      tauto

theorem nodup_put (e : α × ℕ) (t : Rows α) (h : (t.map Prod.fst).Nodup) :
    ((put e t).map Prod.fst).Nodup := by
  induction t with
  | nil => simp [put]
  | cons y ys ih =>
    rw [List.map_cons,List.nodup_cons] at h
    rw [put]
    split
    · exact List.nodup_cons.mpr h
    · rename_i ne
      rw [List.map_cons,List.nodup_cons,keys_put]
      exact ⟨not_or.mpr ⟨Ne.symm ne,h.1⟩,ih h.2⟩

theorem nodup_gather (t : Rows α) : ((gather t).map Prod.fst).Nodup := by
  induction t with
  | nil => simp [gather]
  | cons e t ih => exact nodup_put e (gather t) ih


theorem hist_absent (i : α) (t : Rows α) (h : i ∉ t.map Prod.fst) :
    hist i t = 0 := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    rw [List.map_cons,List.mem_cons,not_or] at h
    simp only [hist,List.map_cons,List.sum_cons,ite_eq_right (Ne.symm h.1),zero_add]
    exact ih h.2

theorem mem_hist (i : α) (a : ℕ) (t : Rows α) (nd : (t.map Prod.fst).Nodup) (ha : a ≠ 0) :
    (i,a) ∈ t ↔ hist i t = a := by
  induction t with
  | nil => simp [hist,Ne.symm ha]
  | cons y t ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rw [List.mem_cons]
    change _ ↔ (if y.1 = i then y.2 else 0) + hist i t = a
    rcases y with ⟨j,b⟩
    by_cases h : i = j
    · subst i
      have hx : (j,a) ∉ t := fun he => nd.1 (List.mem_map.mpr ⟨_,he,rfl⟩)
      simp [hist_absent j t nd.1,hx,eq_comm]
    · simp [h,Ne.symm h,ih nd.2]

theorem mem_packed (e : α × ℕ) (t : Rows α) :
    e ∈ packed t ↔ e.2 ≠ 0 ∧ hist e.1 t = e.2 := by
  rcases e with ⟨i,a⟩
  rw [packed,keep,List.mem_filter]
  by_cases h : a = 0
  · simp [h]
  · simp [h,mem_hist i a _ (nodup_gather t) h,hist_gather]

theorem nodup_packed (t : Rows α) : (packed t).Nodup :=
  (List.Nodup.of_map Prod.fst (nodup_gather t)).filter _

theorem hist_correct {t : Table α} {u : Rows α} (h : (project t).Perm u) (i : α) :
    hist i (strip t) = hist i u := by
  rw [← hist_keep]
  exact (h.map (fun e => if e.1 = i then e.2 else 0)).sum_eq

theorem packed_correct {t : Table α} {u : Rows α} (h : (project t).Perm u) :
    (project (collect t)).Perm (packed u) := by
  rw [project,strip_collect]
  apply (List.perm_ext_iff_of_nodup (nodup_packed (strip t)) (nodup_packed u)).mpr
  intro e
  rw [mem_packed,mem_packed,hist_correct h]

end

section
variable {α β : Type}

theorem project_append (t s : Table α) :
    project (t ++ s) = project t ++ project s := by simp [project,keep,strip]

theorem project_cons (e : α × Cell) (t : Table α) :
    project (e :: t) = if e.2.units = 0 then project t else natRow e :: project t := by
  by_cases he : e.2.units = 0 <;> simp [project,keep,strip,natRow,he]

theorem flat_correct {f : α × Cell → Table β} {g : α × ℕ → Rows β}
    (step : ∀ e, (project (f e)).Perm (g (natRow e))) (zero : ∀ x, g (x,0) = [])
    {t : Table α} {u : Rows α} (ht : (project t).Perm u) :
    (project (t.flatMap f)).Perm (u.flatMap g) := by
  apply List.Perm.trans _ (ht.flatMap_right g)
  clear ht
  induction t with
  | nil => exact .rfl
  | cons e t ih =>
    rw [List.flatMap_cons,project_append,project_cons]
    by_cases he : e.2.units = 0
    · have h' := step e
      simp [natRow,he,zero] at h'
      rw [h',List.nil_append,ite_eq_left he]
      exact ih
    · rw [ite_eq_right he,List.flatMap_cons]
      exact (step e).append ih


theorem map_correct {f : α × Cell → β × Cell} {g : α × ℕ → β × ℕ}
    (step : ∀ e, natRow (f e) = g (natRow e)) (zero : ∀ x, (g (x,0)).2 = 0)
    {t : Table α} {u : Rows α} (ht : (project t).Perm u) :
    (project (t.map f)).Perm (keep (u.map g)) := by
  apply List.Perm.trans _ ((ht.map g).filter _)
  clear ht
  have eq : (project (t.map f)) = keep ((project t).map g) := by
    induction t with
    | nil => rfl
    | cons e t ih =>
      rw [List.map_cons,project_cons,project_cons,ih]
      change (if (natRow (f e)).2 = 0 then _ else _) = _
      rw [step]
      by_cases he : e.2.units = 0
      · simp [he,natRow,zero]
      · rw [ite_eq_right he,List.map_cons]
        by_cases h : (g (natRow e)).2 = 0 <;> simp [keep,h]
  exact List.Perm.of_eq eq
end

def stepN (m : ℕ) (a : Bool) (e : State × ℕ) : Rows State :=
  let z := e.1
  let x := e.2
  keep (if a then [((z.1,emit z true),x)] else
    let p := x * 1 / (2*m+1)
    let q := x * m / (2*m+1)
    [((z.1,emit z true),p), ((true,emit z false),q), ((false,emit z false),q)])

def readN (m : ℕ) : Word → Rows State → Rows State
  | [], t => t
  | a :: w, t => readN m w (packed (t.flatMap (stepN m a)))

theorem readN_correct (m : ℕ) (w : Word) {t : Table State} {u : Rows State}
    (ht : (project t).Perm u) : (project (readWord m w t)).Perm (readN m w u) := by
  induction w generalizing t u with
  | nil => exact ht
  | cons a w ih =>
    rw [readWord,readN]
    apply ih
    apply packed_correct
    apply flat_correct _ _ ht
    · intro e
      cases a <;> exact .rfl
    · intro z
      cases a <;> simp [stepN,keep]

theorem readN_nil (m : ℕ) (w : Word) : readN m w [] = [] := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

def closeN (len : ℕ) (e : State × ℕ) : Word × ℕ :=
  (e.1.2,if e.1.2.length ≤ len ∧ 2^112 / 10^16 ≤ e.2 then e.2 else 0)

def oneN (m len : ℕ) (e : Word × ℕ) : Rows Word :=
  let x := e.2 * 1 / 2
  let t : Rows State := keep [((true,[]),x), ((false,[]),x)]
  keep ((readN m (false :: e.1) t).map (closeN len))

theorem oneN_correct (m len : ℕ) (e : Word × Cell) :
    (project (oneWord m len e)).Perm (oneN m len (natRow e)) := by
  unfold oneN oneWord
  dsimp only
  apply map_correct (fun _ => rfl) (fun z => by simp [closeN])
  apply readN_correct
  exact .rfl


def descendN (k : ℕ) : ℕ → Rows Word → Rows Word
  | 0, t => t
  | r+1, t =>
    let m := 2^(k+r+1)-1
    let len := if r = 0 then 8 else 9
    descendN k r (packed (t.flatMap (oneN m len)))

theorem descendN_correct (k r : ℕ) {t : Table Word} {u : Rows Word}
    (ht : (project t).Perm u) : (project (descend k r t)).Perm (descendN k r u) := by
  induction r generalizing t u with
  | zero => exact ht
  | succ r ih =>
    rw [descend,descendN]
    apply ih
    apply packed_correct
    apply flat_correct (oneN_correct _ _) _ ht
    intro w
    simp [oneN,keep,readN_nil]

def finalN (digits : ℕ) (e : Word × ℕ) : Word × ℕ :=
  (e.1, if 2^112 / 10^digits < e.2 then e.2 else 0)

def sparseRun (k digits : ℕ) : Rows Word :=
  keep ((descendN k (50-k) [([],2^112)]).map (finalN digits))

/-- The sparse computation preserves the entire multiset of positive rows. -/
theorem run_perm (k digits : ℕ) : (project (run k digits)).Perm (sparseRun k digits) := by
  unfold run sparseRun
  apply map_correct (fun _ => rfl) (fun w => by simp [finalN])
  apply descendN_correct
  exact .rfl

/-- Even for a dropped word both sides report the same zero units. -/
theorem run_hist (k digits : ℕ) (w : Word) :
    hist w (strip (run k digits)) = hist w (sparseRun k digits) :=
  hist_correct (run_perm k digits) w

theorem keep_sum {α} (t : Rows α) :
    ((keep t).map Prod.snd).sum = (t.map Prod.snd).sum := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    by_cases h : e.2 = 0 <;> simp [keep,h] at ih ⊢ <;> exact ih

theorem run_sum (k digits : ℕ) :
    ((run k digits).map (fun r => r.2.units)).sum =
      ((sparseRun k digits).map Prod.snd).sum := by
  have h := ((run_perm k digits).map Prod.snd).sum_eq
  rw [project,keep_sum,strip,List.map_map] at h
  exact h

/-- Computing the deficit on the sparse table suffices for the original
real-valued certificate, with all zero-unit rows restored. -/
noncomputable def toTally {k digits : ℕ} {d : ℝ}
    (cert : (((sparseRun k digits).map Prod.snd).sum : ℝ) + d = 2^112) :
    Tally k digits d :=
  ⟨run k digits,rfl,by rw [run_sum]; exact cert⟩



/-- The retained price is unchanged even when the payoff is signed. -/
theorem grid_retain {k digits : ℕ} {d : ℝ} (t : Tally k digits d) (p : Word → ℝ) :
    t.grid.retain (fun i => p (t.rows.get i).1) =
      ((sparseRun k digits).map (fun e => (e.2 : ℝ) / 2^112 * p e.1)).sum := by
  let f := fun e : Word × ℕ => (e.2 : ℝ) / 2^112 * p e.1
  have keep_price (l : Rows Word) : ((keep l).map f).sum = (l.map f).sum := by
    induction l with
    | nil => rfl
    | cons e l ih =>
      by_cases h : e.2 = 0 <;> simp [f,keep,h] at ih ⊢ <;> exact ih
  change (∑ i : Fin t.rows.length, ((t.rows.get i).2.units : ℝ) / 2^112 *
      p (t.rows.get i).1) = _
  rw [sum_indexed t.rows (fun r => (r.2.units : ℝ) / 2^112 * p r.1),t.source]
  have h := ((run_perm k digits).map f).sum_eq
  rw [project,keep_price,strip,List.map_map] at h
  exact h

end HeapBounds.Truncation.Routing.Sparse

