import MSSC.Select

/-! An executable choice of coordinates based on the *observed* counts,
including equalities. This implementation enumerates occurrences and
isolates the correctness question from the fast evaluation problem. -/
namespace MSSC.Greedy

open Select Cells Mixed
variable {α : Type} {r : α → Int}

def encode (w : Form r) (i : α) : Event := ⟨w.x i, w.y i, w.z i, 1⟩

def bad (r : α → Int) (xs : List α) := xs.filter (fun i => decide (r i ≠ 0))
def events (w : Form r) (xs : List α) := (bad r xs).map (encode w)

theorem total_events (w : Form r) (xs : List α) :
    total (events w xs) = (bad r xs).length := by
  unfold events total
  induction bad r xs with
  | nil => rfl
  | cons a ys ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons]
    exact Nat.add_comm _ _

theorem score_events (w : Form r) (p : Nat) (xs : List α) (c : Choice) :
    score p (events w xs) c =
      (bad r (xs.filter fun i => hit p c (encode w i))).length := by
  unfold score events bad
  rw [List.filter_map, List.filter_filter, List.filter_filter]
  have eq : (fun i => ((hit p c ∘ encode w) i && decide (r i ≠ 0))) =
      (fun i => (decide (r i ≠ 0) && hit p c (encode w i))) := by
    funext i
    exact Bool.and_comm _ _
  rw [eq]
  generalize xs.filter _ = ys
  unfold total
  induction ys with
  | nil => rfl
  | cons a ys ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons]
    exact Nat.add_comm _ _

theorem visible (w : Form r) (p : Nat) (hp : 0 < p) (xs : List α)
    (c : Choice) (hq : 0 < c.1) :
    score p (xs.map (encode w)) c =
    score p (events w xs) c + (xs.filter fun i => decide (r i = 0)).length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases hz : r i = 0
    · have he := w.eq i
      have h : hit p c (encode w i) = true := by
        apply decide_eq_true
        exact Filter.noFalseNegative (by omega) (by omega)
          (show w.x i + w.y i = w.z i by omega)
      simp only [score, events, bad, total] at *
      simp [h, hz, ih, Nat.add_assoc, Nat.add_comm]
      rfl
    · simp only [score, events, bad, total] at *
      cases h : hit p c (encode w i) <;> simp [hz, h, ih, Nat.add_assoc]

def choose (w : Form r) (xs : List α) (p B : Nat) :=
  pick p B (xs.map (encode w))

theorem choice_ok (w : Form r) (xs : List α) (p B : Nat) (hp : 0 < p) (hb : 0 < B) :
    choose w xs p B ∈ choices p B ∧
    ∀ c ∈ choices p B, score p (xs.map (encode w)) (choose w xs p B) ≤
      score p (xs.map (encode w)) c := by
  apply best_spec
  have h : 0 < (Filter.primeList p B).length := by
    rw [(Filter.primeSupply p B).1]
    exact Nat.mul_pos hb hp
  have hi := List.getElem_mem h
  have hq := ((Filter.primeSupply p B).2.2 _ hi).2.1
  have hmem : ((Filter.primeList p B)[0],0) ∈ choices p B :=
    choice_mem.mpr ⟨hi,Nat.lt_of_lt_of_le hp hq⟩
  intro eq
  rw [eq] at hmem
  contradiction

theorem modulus_pos {p B : Nat} {c : Choice} (hp : 0 < p) (hc : c ∈ choices p B) :
    0 < c.1 :=
  Nat.lt_of_lt_of_le hp ((Filter.primeSupply p B).2.2 _ (choice_mem.mp hc).1).2.1

def digit (w : Form r) (xs : List α) (p B : Nat) (hp : 0 < p) (hb : 0 < B) :
    Trial r where
  keep i := hit p (choose w xs p B) (encode w i)
  preserves := by
    intro i hi
    have hq := modulus_pos hp (choice_ok w xs p B hp hb).1
    have he := w.eq i
    apply decide_eq_true
    exact Filter.noFalseNegative (by omega) (by omega)
      (show w.x i + w.y i = w.z i by omega)

def width (r : α → Int) (xs : List α) :=
  (0 :: xs.map (fun i => (r i).natAbs.log2)).max (by simp) + 1

theorem digit_bound (w : Form r) (xs : List α) (p : Nat) (hp : 0 < p) :
    let B := width r xs
    let t := digit w xs p B hp (Nat.succ_pos _)
    p * (bad r (xs.filter t.keep)).length ≤ 6 * (bad r xs).length := by
  let B := width r xs
  have hb : 0 < B := Nat.succ_pos _
  have valid : ∀ u ∈ events w xs, Small B u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
    obtain ⟨hx, hn⟩ := List.mem_filter.mp hi
    have le : (r i).natAbs.log2 + 1 ≤ B :=
      Nat.add_le_add_right (List.le_max_of_mem (List.mem_cons.mpr (Or.inr
        (List.mem_map_of_mem (f := fun j => (r j).natAbs.log2) hx)))) _
    simp only [Small, encode, w.eq]
    exact ⟨of_decide_eq_true hn, Nat.lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) le)⟩
  obtain ⟨mem,opt⟩ := choice_ok w xs p B hp hb
  have h := bounded_minimizer p B hp hb _ valid (score p (xs.map (encode w)))
    (xs.filter fun i => decide (r i = 0)).length (fun _ => True) _ (by simp)
    (fun c hc _ => visible w p hp xs c (modulus_pos hp hc)) mem trivial
    (fun c hc _ => opt c hc)
  rw [score_events, total_events] at h
  exact h

def both (t u : Trial r) : Trial r :=
  ⟨fun i => u.keep i && t.keep i,
   fun i hi => by simp [u.preserves i hi,t.preserves i hi]⟩

def build (w : Form r) (xs : List α) : List Nat → Trial r
  | [] => ⟨fun _ => true, by simp⟩
  | b :: bs =>
    let t := digit w xs (8 * 2^b) (width r xs)
      (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.succ_pos _)
    both t (build w (xs.filter t.keep) bs)

theorem build_bound (w : Form r) (xs : List α) (bits : List Nat) :
    2^bits.sum * (bad r (xs.filter (build w xs bits).keep)).length ≤
      (bad r xs).length := by
  induction bits generalizing xs with
  | nil => simp [build, List.filter_eq_self.mpr (show ∀ i ∈ xs, (fun _ => true) i = true from by simp)]
  | cons b bs ih =>
    let p := 8 * 2^b
    have hp : 0 < p := Nat.mul_pos (by decide) (Nat.pow_pos (by decide))
    let t := digit w xs p (width r xs) hp (Nat.succ_pos _)
    let ys := xs.filter t.keep
    have step : 8 * 2^b * (bad r ys).length ≤ 6 * (bad r xs).length :=
      digit_bound w xs p hp
    rw [Nat.mul_assoc] at step
    have eq : xs.filter (build w xs (b :: bs)).keep =
        ys.filter (build w ys bs).keep := by
      unfold ys
      rw [List.filter_filter]
      rfl
    rw [eq, List.sum_cons, Nat.pow_add, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (ih ys)) (by omega)

def maxCuts (cs : Groups α) := (0 :: cs.map List.length).max (by simp)

private theorem flattenCap (cs : Groups α) :
    cs.flatten.length ≤ maxCuts cs * cs.length := by
  have bound : ∀ (l : Groups α), (∀ c ∈ l, c.length ≤ maxCuts cs) →
      l.flatten.length ≤ maxCuts cs * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons c l ih =>
      intro h
      rw [List.flatten_cons, List.length_append, List.length_cons, Nat.mul_succ, Nat.add_comm]
      exact Nat.add_le_add (ih (fun a ha => h a (by simp [ha]))) (h c (by simp))
  exact bound cs (fun c hc => List.le_max_of_mem
    (List.mem_cons.mpr (.inr (List.mem_map_of_mem (f := List.length) hc))))

/-- Square-root many coordinates of square-root many bits each. -/
def bits (K : Nat) :=
  let j := (2*K).log2.sqrt + 1
  List.replicate j j

theorem bits_suffice (K : Nat) : 2*K < 2^(bits K).sum := by
  rw [bits, List.sum_replicate_nat]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (Nat.lt_succ_sqrt _))

def round (w : Form r) (cs : Groups α) := build w cs.flatten (bits (maxCuts cs))

theorem round_half (w : Form r) (cs : Groups α) :
    2 * falseHits (round w cs) cs ≤ cs.length := by
  have eq : falseHits (round w cs) cs =
      (bad r (cs.flatten.filter (round w cs).keep)).length := by
    simp only [falseHits, bad, List.filter_filter, Bool.and_comm]
  rw [eq]
  by_cases zero : maxCuts cs = 0
  · have hs := flattenCap cs
    rw [zero, Nat.zero_mul] at hs
    have nil := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hs)
    simp [nil, bad]
  · have a := build_bound w cs.flatten (bits (maxCuts cs))
    have b : (bad r cs.flatten).length ≤ cs.flatten.length :=
      List.length_filter_le _ _
    have h := Nat.le_trans (Nat.mul_le_mul_right _
      (Nat.le_of_lt (bits_suffice (maxCuts cs)))) (Nat.le_trans a
        (Nat.le_trans b (flattenCap cs)))
    rw [Nat.mul_comm 2 (maxCuts cs), Nat.mul_assoc] at h
    exact Nat.le_of_mul_le_mul_left h (Nat.pos_of_ne_zero zero)

def schedule (w : Form r) (cs : Groups α) : Nat → List (Trial r)
  | 0 => []
  | k+1 =>
    let t := round w cs
    t :: schedule w (pending t cs) k

theorem schedule_budget (w : Form r) (cs : Groups α) (k : Nat) :
    Budget (schedule w cs k) cs ∧ (schedule w cs k).length = k := by
  induction k generalizing cs with
  | zero => exact ⟨trivial,rfl⟩
  | succ k ih =>
    obtain ⟨bound,len⟩ := ih (pending (round w cs) cs)
    exact ⟨⟨round_half w cs,bound⟩, congrArg Nat.succ len⟩

def trials (w : Form r) (cs : Groups α) := schedule w cs (cs.length.log2+1)

theorem complete (w : Form r) (cs : Groups α) :
    (passes (trials w cs) cs).2 = [] ∧
    finish (trials w cs) cs = (passes (trials w cs) cs).1 := by
  unfold trials
  obtain ⟨cap,len⟩ := schedule_budget w cs (cs.length.log2+1)
  exact no_fallback cap (by rw [len]; exact Nat.lt_log2_self)


variable {n : Nat} (β : Nat) (f g : Table n)

def inputForm (k : Nat) (r : Cut n → Int) : Form r :=
  let x := fun i : Cut n => prefixValue (signedDigits β f) k i.2
  let y := fun i : Cut n => prefixValue (right β g i.1) k i.2
  ⟨x,y,fun i => x i + y i - r i,by intro i; omega⟩

def plan (cover : Cover (@Legal n)) : Plan n where
  cover _ _ := cover
  trials k _ r := trials (inputForm β f g k r) cover.groups

/-- Use only the cells closed by modular filters. No terminal scan. -/
def reportOnly (cover : Cover (@Legal n)) : Report n :=
  fun k h s =>
    let w := inputForm β f g k (residual β f g k h)
    let finished := (passes (trials w cover.groups) cover.groups).1
    flags (tags β f g k s) (project s finished)

theorem report_eq (cover : Cover (@Legal n)) :
    reportOnly β f g cover = report β f g (plan β f g cover) := by
  funext k h s
  simp only [reportOnly, report, plan, (complete _ _).2]

theorem certified (cover : Cover (@Legal n)) :
    Certified β f g (zeroFlags (reportOnly β f g cover))
      (oneFlags (reportOnly β f g cover)) := by
  rw [report_eq]
  exact report_certified _ _ _ _

theorem convolution (cover : Cover (@Legal n)) (hf : Bounded β f) (hg : Bounded β g) :
    Convolution f g (result β (reportOnly β f g cover)) := by
  rw [result_eq]
  exact certifiedConvolution hf hg (certified β f g cover)

def compute : Table n := result β (reportOnly β f g (fullCover n))

/-- Unconditional correctness for bounded signed inputs. This executable
model scans lists of candidates, with no fast running-time assertion. -/
theorem compute_correct (hf : Bounded β f) (hg : Bounded β g) :
    compute β f g = reference f g :=
  (convolution β f g _ hf hg).eq_reference

end MSSC.Greedy
