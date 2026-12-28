import DualColoring.Local

/-!
# Combinatorial budget of the direct local-basis search

One unit here is an inner-loop visit such as a rank pair or a single mask
under one elementary row operation. The theorem bounds the displayed loop
budgets. It does not verify a RAM implementation or the running time of Lean
evaluation. Input reduction, graph scans, field setup and random sampling are
outside the search count.
-/

namespace DualColoring.Cost

open Lean.Grind DualColoring.Substitution DualColoring.Local DualColoring.Circuit

/-- Per mask, allow three zeta sweeps over coordinate-rank pairs, all
rank pairs for schoolbook multiplication, and three passes over ranks for
initialization and extraction. Counting even the skipped masks is safe. -/
def ranked (d : Nat) : Nat :=
  (3 * (d * (d + 1)) + (d + 1)^2 + 3 * (d + 1)) * 2^d

theorem ranked_bound (d : Nat) : ranked d ≤ 7 * (d + 1)^2 * 2^d := by
  apply Nat.mul_le_mul_right
  have h : d * (d + 1) ≤ (d + 1)^2 := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  have h' : d + 1 ≤ (d + 1)^2 := Nat.le_pow (by decide)
  omega

/-- Bound for the full product that accumulates a completed root. -/
theorem full_bound {t : Nat} (ht : 0 < t) :
    ranked t ≤ 28 * (t^2 * 2^t) := by
  calc
    _ ≤ 7 * (2*t)^2 * 2^t :=
      Nat.le_trans (ranked_bound t) (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)))
    _ = _ := by grind

/-- Each substitution uses one smaller ranked product and four mask passes
for copying, indexing, extraction and scattering. -/
def update (t : Nat) : Nat := ranked (t - 1) + 4 * 2^t

theorem update_bound {t : Nat} (ht : 0 < t) :
    update t ≤ 11 * (t^2 * 2^t) := by
  have h := ranked_bound (t - 1)
  rw [Nat.sub_add_cancel ht] at h
  have h' : 2^(t - 1) ≤ 2^t := Nat.pow_le_pow_right (by decide) (by omega)
  have u := Nat.le_trans h (Nat.mul_le_mul_left _ h')
  rw [Nat.mul_assoc] at u
  have v : 2^t ≤ t^2 * 2^t := Nat.le_mul_of_pos_left _ (Nat.pow_pos ht)
  unfold update
  omega

/-- For m columns allow one swap, one scaling and t - 1 additions per
column. Each of the m inputs and one output undergoes a copy and one mask
pass per operation. Elimination itself gets m + 1 slots per operation. -/
def changes (t m : Nat) : Nat :=
  (m + 1) * (m * (t + 1) + 1) * 2^t + m * (t + 1) * (m + 1)

/-- One cleared table plus an adjacency and tag budget for every subset
of the earlier neighbors, without an algebra product inside the subset loop. -/
def cliques (t m : Nat) : Nat :=
  2^t + (m + 1)^2 * 2^m

/-- Local adjacency, labels, restriction of m multipliers and one extra pass. -/
def setup (t m : Nat) : Nat := m^2 + t + (m + 1) * 2^t

/-- Per-root budget, parametrized by the count of actual nonlinear updates. -/
def rootBudget (t m calls : Nat) : Nat :=
  setup t m + cliques t m + changes t m + calls * update t + ranked t

private theorem common {m t : Nat} (hm : m < t) :
    2^t ≤ t^4 * 2^t ∧ t^2 * 2^t ≤ t^4 * 2^t ∧ t^3 * 2^t ≤ t^4 * 2^t := by
  have ht : 0 < t := by omega
  exact ⟨Nat.le_mul_of_pos_left _ (Nat.pow_pos ht),
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht (by decide)),
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right ht (by decide))⟩

theorem changes_bound {m t : Nat} (hm : m < t) :
    changes t m ≤ 5 * (t^4 * 2^t) := by
  have ht : 0 < t := by omega
  have ops : m * (t + 1) ≤ 2 * t^2 := by
    calc
      _ ≤ t * (2*t) := Nat.mul_le_mul (Nat.le_of_lt hm) (by omega)
      _ = _ := by grind
  have h2 : 0 < t^2 := Nat.pow_pos ht
  have h := (common hm).2.2
  have top : (m + 1) * (m * (t + 1) + 1) * 2^t ≤ 3 * (t^4 * 2^t) := by
    calc
      _ ≤ t * (3 * t^2) * 2^t :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul hm (by omega))
      _ = 3 * (t^3 * 2^t) := by grind
      _ ≤ _ := Nat.mul_le_mul_left 3 h
  have extra : m * (t + 1) * (m + 1) ≤ 2 * (t^4 * 2^t) := by
    calc
      _ ≤ 2 * t^2 * t := Nat.mul_le_mul ops hm
      _ = 2 * t^3 := by grind
      _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.le_trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))) h)
  unfold changes
  omega

theorem cliques_bound {m t : Nat} (hm : m < t) :
    cliques t m ≤ 2 * (t^4 * 2^t) := by
  obtain ⟨h, h2, _⟩ := common hm
  have u : (m + 1)^2 * 2^m ≤ t^2 * 2^t :=
    Nat.mul_le_mul (Nat.pow_le_pow_left hm 2)
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hm))
  unfold cliques
  omega

theorem setup_bound {m t : Nat} (hm : m < t) :
    setup t m ≤ 3 * (t^4 * 2^t) := by
  have h2 := (common hm).2.1
  have x : t ≤ t^2 := Nat.le_pow (by decide)
  have y : m^2 ≤ t^2 := Nat.pow_le_pow_left (Nat.le_of_lt hm) 2
  have z : t^2 ≤ t^2 * 2^t := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  have p : (m + 1) * 2^t ≤ t^2 * 2^t := Nat.mul_le_mul_right _ (by omega)
  unfold setup
  omega

theorem root_bound {m t c : Nat} (hm : m < t) (hc : c ≤ t^2) :
    rootBudget t m c ≤ 49 * (t^4 * 2^t) := by
  have ht : 0 < t := by omega
  have hu : c * update t ≤ 11 * (t^4 * 2^t) := by
    calc
      _ ≤ t^2 * (11 * (t^2 * 2^t)) := Nat.mul_le_mul hc (update_bound ht)
      _ = _ := by grind
  have hf := Nat.le_trans (full_bound ht) (Nat.mul_le_mul_left 28 (common hm).2.1)
  have hs := setup_bound hm
  have hq := cliques_bound hm
  have hl := changes_bound hm
  unfold rootBudget
  omega

variable {ι R : Type} [CommSemiring R] (P : Presentation ι R)

/-- A job consists of the original active coordinates and their multipliers.
Use the counter from elimination and one replay call per saved entry. -/
def job (t : Nat) (ps : List (ι × R)) : Nat :=
  rootBudget t ps.length ((P.plan ps).2 + (P.prepare ps).length)

theorem job_bound {t : Nat} {ps : List (ι × R)} (hm : ps.length < t) :
    job P t ps ≤ 49 * (t^4 * 2^t) := by
  unfold job
  apply root_bound hm
  rw [P.update_count, Nat.pow_two]
  exact Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul (Nat.le_of_lt hm) hm)

/-- Abstract search on a sequence of jobs, one per remaining vertex. -/
def search (t : Nat) (jobs : List (List (ι × R))) : Nat :=
  (jobs.map (job P t)).sum

private theorem search_aux {t : Nat} {jobs : List (List (ι × R))}
    (sizes : ∀ ps ∈ jobs, ps.length < t) :
    search P t jobs ≤ jobs.length * (49 * (t^4 * 2^t)) := by
  induction jobs with
  | nil => simp [search]
  | cons ps rest ih =>
    have step := job_bound P (sizes ps List.mem_cons_self)
    have tail := ih (fun x hx => sizes x (List.mem_cons_of_mem _ hx))
    unfold search at tail ⊢
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add tail step

/-- Uniform combinatorial bound for any job sequence satisfying the degree
and size restrictions. Jobs may have zero active coordinates. -/
theorem search_bound {n k t : Nat} {jobs : List (List (ι × R))}
    (count : jobs.length ≤ n) (rank : t ≤ k)
    (sizes : ∀ ps ∈ jobs, ps.length < t) :
    search P t jobs ≤ 49 * n * k^4 * 2^k := by
  calc
    _ ≤ jobs.length * (49 * (t^4 * 2^t)) := search_aux P sizes
    _ ≤ n * (49 * (k^4 * 2^k)) := Nat.mul_le_mul count
      (Nat.mul_le_mul_left 49 (Nat.mul_le_mul (Nat.pow_le_pow_left rank 4)
        (Nat.pow_le_pow_right (by decide) rank)))
    _ = _ := by grind

/-- The actual list passed to the substitution by each root evaluator,
with the same guard on earlier entries as in the local recurrence. -/
def localJobs {C : Choices} {L : Nat → R} {P : Presentation ι R}
    (D : ∀ v, Basis P C L v) (y : Nat → Nat → R) (N : Nat) : List (List (ι × R)) :=
  (List.range N).map fun v =>
    let previous := fun i => if i < v then localRoot D y i else 0
    (D v).active.map fun i => (i, (D v).forward (previous ((D v).leaf i)))

/-- Specialization to the active coordinates of the local basis recurrence.
The charge uses the plan counts, without charging for recursive recomputation
of earlier values. A direct implementation stores those values in tables. -/
theorem local_search_bound {n N t k : Nat} {C : Choices} {L : Nat → R}
    {P : Presentation ι R} (D : ∀ v, Basis P C L v) (y : Nat → Nat → R)
    (count : N ≤ n) (rank : t ≤ k) (sizes : ∀ v < N, (D v).active.length < t) :
    search P t (localJobs D y N) ≤ 49 * n * k^4 * 2^k := by
  apply search_bound P _ rank
  · intro ps hps
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hps
    rw [List.length_map]
    exact sizes v (List.mem_range.mp hv)
  · simpa only [localJobs, List.length_map, List.length_range] using count

/-- An explicit allocation budget. One n by n graph matrix, N labels of
length t, eight square arrays for local bookkeeping, N global root tables,
two sets of t pending or saved tables, three ranked buffers and eight extra
tables. This assumes sequential reuse of buffers and excludes field setup. -/
def storage (n N t : Nat) : Nat :=
  n^2 + (N * t + 8 * t^2) + (N + 2 * t + 3 * (t + 1) + 8) * 2^t

theorem storage_bound {n N t k : Nat} (ht : 0 < t) (small : t ≤ N)
    (order : N ≤ n) (rank : t ≤ k) :
    storage n N t ≤ n^2 + 26 * n * 2^k := by
  have p : 2^t ≤ 2^k := Nat.pow_le_pow_right (by decide) rank
  have q : t ≤ 2^k := Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) p
  have a : N * t ≤ n * 2^k := Nat.mul_le_mul order q
  have b : t^2 ≤ n * 2^k := by
    rw [Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_trans small order) q
  have c : (N + 2 * t + 3 * (t + 1) + 8) * 2^t ≤ 17 * n * 2^k :=
    Nat.mul_le_mul (by omega) p
  rw [Nat.mul_assoc 17] at c
  unfold storage
  rw [Nat.mul_assoc 26]
  omega

end DualColoring.Cost
