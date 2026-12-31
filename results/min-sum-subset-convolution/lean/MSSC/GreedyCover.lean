import Std

/-!
Deterministic covering for finite incidence structures. Occurrences of items
and of choices are counted with repetitions. The averaging argument and the
iteration bound are separate so that a conditional-expectation selector can
be substituted for an explicit scan of the choices.
-/
namespace MSSC.Covering
universe u v
variable {α : Type u} {δ : Type v}

private def removeHits (hits : δ → α → Bool) (xs : List α) (d : δ) : List α :=
  xs.filter (fun x => !hits d x)

private theorem partition_size (hits : δ → α → Bool) (xs : List α) (d : δ) :
    (xs.filter (hits d)).length + (removeHits hits xs d).length = xs.length := by
  unfold removeHits
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases z : hits d x <;> simp [z] <;> omega

private def remain (hits : δ → α → Bool) (xs : List α) : List δ → List α
  | [] => xs
  | d :: ds => remain hits (removeHits hits xs d) ds

private theorem mem_remain (hits : δ → α → Bool) (xs : List α) (ds : List δ) (x : α) :
    x ∈ remain hits xs ds ↔ x ∈ xs ∧ ∀ d ∈ ds, hits d x = false := by
  induction ds generalizing xs with
  | nil => simp [remain]
  | cons d ds ih => simp [remain, ih, removeHits, and_assoc]

private theorem remain_append (hits : δ → α → Bool) (xs : List α) (ds es : List δ) :
    remain hits xs (ds ++ es) = remain hits (remain hits xs ds) es := by
  induction ds generalizing xs with
  | nil => rfl
  | cons d ds ih => simp only [List.cons_append, remain, ih]

/-- Pick actions on the currently uncovered list. In particular the empty
instance returns an empty list without calling the selector. -/
private def takeSteps (pick : List α → δ) (hits : δ → α → Bool) (xs : List α) :
    Nat → List δ
  | 0 => []
  | k+1 => if xs.isEmpty then [] else
      let d := pick xs
      d :: takeSteps pick hits (removeHits hits xs d) k

private theorem take_empty (pick : List α → δ) (hits : δ → α → Bool) (k : Nat) :
    takeSteps pick hits [] k = [] := by cases k <;> simp [takeSteps]

private theorem take_nonempty {xs : List α} (pick : List α → δ) (hits : δ → α → Bool)
    (k : Nat) (h : xs ≠ []) :
    takeSteps pick hits xs (k+1) =
      pick xs :: takeSteps pick hits (removeHits hits xs (pick xs)) k := by
  cases xs with
  | nil => contradiction
  | cons => simp [takeSteps]

private theorem take_append (pick : List α → δ) (hits : δ → α → Bool)
    (xs : List α) (k l : Nat) :
    takeSteps pick hits xs (k+l) =
      takeSteps pick hits xs k ++
        takeSteps pick hits (remain hits xs (takeSteps pick hits xs k)) l := by
  induction k generalizing xs with
  | zero => simp [takeSteps, remain]
  | succ k ih =>
    by_cases h : xs = []
    · simp [h, take_empty, remain]
    · rw [Nat.succ_add, take_nonempty pick hits _ h, take_nonempty pick hits k h,
        remain, List.cons_append, ih]

private theorem take_length (pick : List α → δ) (hits : δ → α → Bool)
    (xs : List α) (k : Nat) : (takeSteps pick hits xs k).length ≤ k := by
  induction k generalizing xs with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    by_cases h : xs = []
    · simp [h, take_empty]
    · rw [take_nonempty pick hits k h, List.length_cons]
      exact Nat.succ_le_succ (ih _)

private theorem take_mem (pick : List α → δ) (hits : δ → α → Bool)
    (xs : List α) (k : Nat) (d : δ) (hd : d ∈ takeSteps pick hits xs k) :
    ∃ ys, (∀ x ∈ ys, x ∈ xs) ∧ ys ≠ [] ∧ d = pick ys := by
  induction k generalizing xs with
  | zero => simp [takeSteps] at hd
  | succ k ih =>
    by_cases h : xs = []
    · simp [h,take_empty] at hd
    rw [take_nonempty pick hits k h] at hd
    rcases List.mem_cons.mp hd with eq|tail
    · exact ⟨xs,fun _ hx => hx,h,eq⟩
    · obtain ⟨ys,sub,ne,eq⟩ := ih _ tail
      exact ⟨ys,fun x hx => (List.mem_filter.mp (sub x hx)).1,ne,eq⟩

/-- Each selected action removes at least the indicated fraction of the
remaining list. This formulation permits arbitrary deterministic selectors. -/
def Removes (xs : List α) (pick : List α → δ) (hits : δ → α → Bool) (den num : Nat) : Prop :=
  ∀ ys : List α, (∀ x ∈ ys, x ∈ xs) → ys ≠ [] →
    num * ys.length ≤ den * (ys.filter (hits (pick ys))).length

private theorem Removes.restrict {xs ys : List α} {pick : List α → δ}
    {hits : δ → α → Bool} {den num : Nat} (good : Removes xs pick hits den num)
    (sub : ∀ x ∈ ys, x ∈ xs) : Removes ys pick hits den num :=
  fun zs hz => good zs (fun x hx => sub x (hz x hx))

private theorem remain_le (hits : δ → α → Bool) (xs : List α) (ds : List δ) :
    (remain hits xs ds).length ≤ xs.length := by
  induction ds generalizing xs with
  | nil => exact Nat.le_refl _
  | cons d ds ih =>
    exact Nat.le_trans (ih (removeHits hits xs d)) (List.length_filter_le _ _)

variable {xs : List α} {pick : List α → δ} {hits : δ → α → Bool} {den num : Nat}

/-- Charge every step against the final remaining length, which is no
larger than the length at the beginning of any earlier step. -/
private theorem progress (good : Removes xs pick hits den num) (k : Nat) :
    let r := (remain hits xs (takeSteps pick hits xs k)).length
    (num*k)*r + den*r ≤ den*xs.length := by
  induction k generalizing xs with
  | zero => simp [takeSteps, remain]
  | succ k ih =>
    by_cases h : xs = []
    · simp [h, take_empty, remain]
    let ys := removeHits hits xs (pick xs)
    let r := (remain hits ys (takeSteps pick hits ys k)).length
    have rest : (num*k)*r + den*r ≤ den*ys.length :=
      ih (good.restrict (ys := ys) (fun _ hx => (List.mem_filter.mp hx).1))
    have now : num*r ≤ den*(xs.filter (hits (pick xs))).length :=
      Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_trans
        (remain_le hits ys _) (List.length_filter_le _ _))) (good xs (fun _ hx => hx) h)
    have part : den * (xs.filter (hits (pick xs))).length + den * ys.length =
        den * xs.length := by
      rw [← Nat.mul_add, show (xs.filter (hits (pick xs))).length + ys.length =
        xs.length from partition_size hits xs (pick xs)]
    rw [take_nonempty pick hits k h, remain]
    change (num*(k+1))*r + den*r ≤ den*xs.length
    rw [Nat.mul_succ, Nat.add_mul]
    omega

theorem coverCeil_le (den num : Nat) (hn : 0 < num) :
    den ≤ num * ((den+num-1)/num) := by
  have eq := Nat.div_add_mod (den+num-1) num
  have lt := Nat.mod_lt (den+num-1) hn
  omega

private theorem half (good : Removes xs pick hits den num) (hn : 0 < num) (hd : num ≤ den) :
    2 * (remain hits xs (takeSteps pick hits xs ((den+num-1)/num))).length ≤ xs.length := by
  let k := (den+num-1)/num
  let r := (remain hits xs (takeSteps pick hits xs k)).length
  have h : (num*k)*r + den*r ≤ den*xs.length := progress good k
  have cap : den*r ≤ (num*k)*r := Nat.mul_le_mul_right _ (coverCeil_le den num hn)
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < den by omega)
  change den * (2*r) ≤ _
  rw [Nat.two_mul, Nat.mul_add]
  omega

private theorem halves (good : Removes xs pick hits den num) (hn : 0 < num)
    (hd : num ≤ den) (b : Nat) :
    2^b * (remain hits xs (takeSteps pick hits xs (((den+num-1)/num)*b))).length
      ≤ xs.length := by
  let k := (den+num-1)/num
  induction b with
  | zero => simp [takeSteps, remain]
  | succ b ih =>
    let ys := remain hits xs (takeSteps pick hits xs (k*b))
    have sub : ∀ x ∈ ys, x ∈ xs := fun x h => ((mem_remain _ _ _ x).mp h).1
    have cap := Nat.mul_le_mul_left (2^b) (half (good.restrict sub) hn hd)
    rw [Nat.mul_succ, take_append, remain_append, Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans cap ih

/-- A logarithmic number of halving phases, stopping on an empty list. -/
def coverWith (xs : List α) (pick : List α → δ) (hits : δ → α → Bool)
    (den num : Nat) : List δ :=
  takeSteps pick hits xs (((den+num-1)/num)*(xs.length.log2+1))

theorem coverWith_spec (xs : List α) (pick : List α → δ) (hits : δ → α → Bool)
    (den num : Nat) (hn : 0 < num) (hd : num ≤ den) (good : Removes xs pick hits den num) :
    (∀ x ∈ xs, ∃ d ∈ coverWith xs pick hits den num, hits d x = true) ∧
    (∀ d ∈ coverWith xs pick hits den num,
      ∃ ys, (∀ x ∈ ys, x ∈ xs) ∧ ys ≠ [] ∧ d = pick ys) ∧
    (coverWith xs pick hits den num).length ≤ ((den+num-1)/num)*(xs.length.log2+1) := by
  refine ⟨?_,take_mem pick hits xs _,take_length pick hits xs _⟩
  intro x hx
  let ds := coverWith xs pick hits den num
  have b : 2^(xs.length.log2+1)*(remain hits xs ds).length ≤ xs.length :=
    halves good hn hd _
  apply Classical.byContradiction
  intro miss
  have here : x ∈ remain hits xs ds := by
    apply (mem_remain _ _ _ _).mpr
    refine ⟨hx, fun d hd' => ?_⟩
    cases h : hits d x with
    | false => rfl
    | true => exact (miss ⟨d,hd',h⟩).elim
  have bound := Nat.mul_le_mul_left (2^(xs.length.log2+1))
    (show 1 ≤ (remain hits xs ds).length from List.length_pos_of_mem here)
  rw [Nat.mul_one] at bound
  exact Nat.not_lt_of_ge (Nat.le_trans bound b) (Nat.lt_log2_self)


/-- Double counting, including repeated items and repeated actions. -/
theorem filter_sum_swap (xs : List α) (choices : List δ) (hits : δ → α → Bool) :
    (choices.map fun d => (xs.filter (hits d)).length).sum =
      (xs.map fun x => (choices.filter (fun d => hits d x)).length).sum := by
  induction xs with
  | nil =>
    induction choices with
    | nil => rfl
    | cons a l ih => simpa using ih
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    clear ih
    induction choices with
    | nil => rfl
    | cons d ds ih =>
      rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ih]
      cases e : hits d x <;> simp [e] <;> omega

private theorem lower (xs : List α) (choices : List δ) (hits : δ → α → Bool)
    (den num : Nat)
    (density : ∀ x ∈ xs, num*choices.length ≤
      den*(choices.filter (fun d => hits d x)).length) :
    num*choices.length*xs.length ≤
      den * (xs.map fun x => (choices.filter (fun d => hits d x)).length).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have head := density x List.mem_cons_self
    have rest := ih (fun a ha => density a (List.mem_cons_of_mem _ ha))
    rw [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

private theorem upper (choices : List δ) (f : δ → Nat) (m : Nat)
    (top : ∀ d ∈ choices, f d ≤ m) :
    (choices.map f).sum ≤ choices.length * m := by
  induction choices with
  | nil => simp
  | cons d ds ih =>
    have head := top d List.mem_cons_self
    have tail := ih (fun a ha => top a (List.mem_cons_of_mem _ ha))
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

theorem max_hits (xs : List α) (choices : List δ) (hits : δ → α → Bool)
    (den num : Nat) (hc : choices ≠ [])
    (density : ∀ x ∈ xs, num*choices.length ≤
      den*(choices.filter (fun d => hits d x)).length)
    (best : δ) (optimal : ∀ d ∈ choices, (xs.filter (hits d)).length ≤
      (xs.filter (hits best)).length) :
    num * xs.length ≤ den * (xs.filter (hits best)).length := by
  have h := lower xs choices hits den num density
  rw [← filter_sum_swap] at h
  have high := upper choices (fun d => (xs.filter (hits d)).length)
    (xs.filter (hits best)).length optimal
  have gain := Nat.le_trans h (Nat.mul_le_mul_left den high)
  rw [Nat.mul_comm num choices.length, Nat.mul_assoc choices.length,
    Nat.mul_left_comm den] at gain
  exact Nat.le_of_mul_le_mul_left gain (List.length_pos_iff.mpr hc)

/-- Ties retain the first candidate, so the result is lexicographic on
a sorted list. This scan does not need an ordering on actions. -/
def firstMax (score : δ → Nat) (a : δ) (as : List δ) : δ :=
  as.foldl (fun i j => if score i < score j then j else i) a

theorem firstMax_spec (score : δ → Nat) (a : δ) (as : List δ) :
    firstMax score a as ∈ a :: as ∧ ∀ b ∈ a :: as, score b ≤ score (firstMax score a as) := by
  unfold firstMax
  induction as generalizing a with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons]
    have best := ih (if score a < score b then b else a)
    simp only [List.mem_cons] at *
    split at * <;> grind

/-- Scan all choices at each step and maximize the number of newly covered
items. Empty choices return no actions. -/
def greedyCover (xs : List α) (choices : List δ) (hits : δ → α → Bool)
    (den num : Nat) : List δ :=
  match choices with
  | [] => []
  | d :: ds =>
    coverWith xs (fun ys => firstMax (fun i => (ys.filter (hits i)).length) d ds)
      hits den num

theorem greedyCover_spec (xs : List α) (choices : List δ) (hits : δ → α → Bool)
    (den num : Nat) (hc : choices ≠ []) (hn : 0 < num) (hd : num ≤ den)
    (density : ∀ x ∈ xs, num * choices.length ≤
      den * (choices.filter (fun d => hits d x)).length) :
    (∀ x ∈ xs, ∃ d ∈ greedyCover xs choices hits den num, hits d x = true) ∧
    (∀ d ∈ greedyCover xs choices hits den num, d ∈ choices) ∧
    (greedyCover xs choices hits den num).length ≤ ((den + num - 1) / num) * (xs.length.log2 + 1) := by
  cases choices with
  | nil => contradiction
  | cons d ds =>
    let pick := fun ys : List α => firstMax (fun i => (ys.filter (hits i)).length) d ds
    have good : Removes xs pick hits den num := by
      intro ys sub _
      exact max_hits ys (d::ds) hits den num hc (fun x h => density x (sub x h))
        _ (firstMax_spec _ d ds).2
    obtain ⟨covers,inside,small⟩ := coverWith_spec xs pick hits den num hn hd good
    refine ⟨covers,?_,small⟩
    intro a ha
    obtain ⟨ys,_,_,rfl⟩ := inside a ha
    exact (firstMax_spec _ d ds).1

-- First choose the more frequent parity, then the only one still missing.
#guard greedyCover [0,1,1,2,3] [0,1] (fun d x => x % 2 == d) 2 1 == [1,0]
#guard greedyCover ([] : List Nat) [0,1] (fun d x => x % 2 == d) 2 1 == []
#guard greedyCover [0,1] [1,0] (fun d x => x == d) 2 1 == [1,0]

end MSSC.Covering
