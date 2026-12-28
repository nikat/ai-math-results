import MSSC.Convolution

/-! Failed cells are retried on the original lists. An exact scan of
unresolved cells makes the function total. Under the halving bounds
this last scan has empty input. -/
namespace MSSC.Cells
variable {α : Type} {V : α → Prop} {r : α → Int}

abbrev Groups (α : Type) := List (List α)

structure Cover (V : α → Prop) where
  groups : Groups α
  legal : ∀ c ∈ groups, ∀ i ∈ c, V i
  complete : ∀ i, V i → i ∈ groups.flatten

structure Trial (r : α → Int) where
  keep : α → Bool
  preserves : ∀ i, r i = 0 → keep i = true

def Trial.exact (r : α → Int) : Trial r :=
  ⟨fun i => decide (r i = 0), fun _ h => decide_eq_true h⟩

def good (t : Trial r) (c : List α) : Bool :=
  decide (((c.filter t.keep).map r).sum = 0)

def closed (t : Trial r) (cs : Groups α) : Groups α :=
  (cs.filter (good t)).map (fun c => c.filter t.keep)

def pending (t : Trial r) (cs : Groups α) : Groups α :=
  cs.filter (fun c => !(good t c))

def passes (ts : List (Trial r)) (cs : Groups α) : Groups α × Groups α :=
  match ts with
  | [] => ([], cs)
  | t :: tail =>
    let more := passes tail (pending t cs)
    (closed t cs ++ more.1, more.2)

def finish (ts : List (Trial r)) (cs : Groups α) : Groups α :=
  let z := passes ts cs
  z.1 ++ closed (Trial.exact r) z.2

theorem good_if_zero (t : Trial r) (c : List α)
    (h : ∀ i ∈ c.filter t.keep, r i = 0) : good t c = true := by
  unfold good
  apply decide_eq_true
  generalize c.filter t.keep = xs at *
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, List.sum_cons, h a (by simp), Int.zero_add]
    exact ih (fun i hi => h i (by simp [hi]))

private theorem closed_spec {t : Trial r} {cs : Groups α}
    (legal : ∀ c ∈ cs, ∀ i ∈ c, V i) :
    ∀ c ∈ closed t cs, (∀ i ∈ c, V i) ∧ (c.map r).sum = 0 := by
  intro c hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  obtain ⟨hin, eq⟩ := List.mem_filter.mp hd
  exact ⟨fun i hi => legal d hin i (List.mem_filter.mp hi).1, of_decide_eq_true eq⟩

private theorem finish_cons (t : Trial r) (ts : List (Trial r)) (cs : Groups α) :
    finish (t :: ts) cs = closed t cs ++ finish ts (pending t cs) := by
  simp [finish, passes, List.append_assoc]

theorem finish_spec (ts : List (Trial r)) (cs : Groups α)
    (legal : ∀ c ∈ cs, ∀ i ∈ c, V i) :
    ∀ c ∈ finish ts cs, (∀ i ∈ c, V i) ∧ (c.map r).sum = 0 := by
  induction ts generalizing cs with
  | nil => exact closed_spec (t := Trial.exact r) legal
  | cons t ts ih =>
    rw [finish_cons]
    intro c hc
    rcases List.mem_append.mp hc with h|h
    · exact closed_spec legal c h
    · exact ih _ (fun d hd => legal d (List.mem_filter.mp hd).1) c h

private theorem closed_keeps (t : Trial r) {cs : Groups α} {c : List α}
    (hc : c ∈ cs) (ok : good t c = true) {i : α} (hi : i ∈ c) (hz : r i = 0) :
    i ∈ (closed t cs).flatten :=
  List.mem_flatten.mpr ⟨c.filter t.keep,
    List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, ok⟩, rfl⟩,
    List.mem_filter.mpr ⟨hi, t.preserves i hz⟩⟩

theorem finish_keeps (ts : List (Trial r)) (cs : Groups α) (i : α)
    (hi : i ∈ cs.flatten) (hz : r i = 0) : i ∈ (finish ts cs).flatten := by
  induction ts generalizing cs with
  | nil =>
    obtain ⟨c, hc, hin⟩ := List.mem_flatten.mp hi
    refine closed_keeps (Trial.exact r) hc (good_if_zero _ c ?_) hin hz
    intro j hj
    exact of_decide_eq_true (List.mem_filter.mp hj).2
  | cons t ts ih =>
    obtain ⟨c, hc, hin⟩ := List.mem_flatten.mp hi
    rw [finish_cons, List.flatten_append, List.mem_append]
    cases ok : good t c with
    | true => exact .inl (closed_keeps t hc ok hin hz)
    | false =>
      refine .inr (ih _ (List.mem_flatten.mpr ⟨c, ?_, hin⟩))
      exact List.mem_filter.mpr ⟨hc, by simp [ok]⟩

def flags (cost : α → Int) (cs : Groups α) : Bool × Bool :=
  (cs.flatten.any (fun i => decide (cost i = 0)),
   cs.flatten.any (fun i => decide (cost i = 1)))

theorem finish_evidence (cover : Cover V) (ts : List (Trial r)) (cost : α → Int) :
    let cells := finish ts cover.groups
    let bits := flags cost cells
    CellEvidence V r cost bits.1 bits.2 cells := by
  have hs := finish_spec ts cover.groups cover.legal
  exact ⟨fun c hc => (hs c hc).1, fun i hi => finish_keeps ts _ i (cover.complete i hi),
    fun c hc => (hs c hc).2, rfl, rfl⟩

def falseHits (t : Trial r) (cs : Groups α) : Nat :=
  (cs.flatten.filter fun i => t.keep i && decide (r i ≠ 0)).length

theorem open_le_falseHits (t : Trial r) (cs : Groups α) :
    (pending t cs).length ≤ falseHits t cs := by
  induction cs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have step : falseHits t (c :: cs) = falseHits t [c] + falseHits t cs := by
      simp [falseHits, List.filter_append]
    rw [step]
    cases ok : good t c with
    | true =>
      have eq : pending t (c :: cs) = pending t cs := by simp [pending, ok]
      rw [eq]
      omega
    | false =>
      have eq : pending t (c :: cs) = c :: pending t cs := by simp [pending, ok]
      have hpos : falseHits t [c] ≠ 0 := by
        intro h
        simp only [falseHits, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.length_eq_zero_iff] at h
        have : good t c = true := by
          apply good_if_zero
          intro i hi
          obtain ⟨hc, ht⟩ := List.mem_filter.mp hi
          by_cases he : r i = 0
          · exact he
          · have bad : i ∈ c.filter (fun j => t.keep j && decide (r j ≠ 0)) :=
              List.mem_filter.mpr ⟨hc, by simp [ht, he]⟩
            rw [h] at bad
            contradiction
        simp [ok] at this
      rw [eq, List.length_cons]
      omega

def Budget : List (Trial r) → Groups α → Prop
  | [], _ => True
  | t :: ts, cs => 2 * falseHits t cs ≤ cs.length ∧ Budget ts (pending t cs)

theorem remaining {ts : List (Trial r)} {cs : Groups α} (h : Budget ts cs) :
    2 ^ ts.length * (passes ts cs).2.length ≤ cs.length := by
  induction ts generalizing cs with
  | nil => simp [passes]
  | cons t ts ih =>
    obtain ⟨cap, next⟩ := h
    have small := open_le_falseHits t cs
    have tail := ih next
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
    simp only [passes]
    omega

theorem no_fallback {ts : List (Trial r)} {cs : Groups α} (h : Budget ts cs)
    (enough : cs.length < 2 ^ ts.length) :
    (passes ts cs).2 = [] ∧ finish ts cs = (passes ts cs).1 := by
  have len : (passes ts cs).2.length = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro pos
    have h1 := Nat.mul_le_mul_left (2^ts.length) pos
    have h2 := remaining h
    rw [Nat.mul_one] at h1
    omega
  have none := List.length_eq_zero_iff.mp len
  exact ⟨none, by simp [finish, none, closed]⟩

end MSSC.Cells
