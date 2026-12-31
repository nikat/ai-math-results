import MSSC.OrderMath

/-! Count every equal-key pair with exactly one positive payload.
Within each sorted run only the two multiplicities are needed. -/
namespace MSSC.RAM.Flow.OrderK

variable {xs ys : List Entry} {x : Entry} {w : Nat}

def lefts (xs : List Entry) (k : Nat) : Nat :=
  xs.countP (fun e => decide (e.1 = k ∧ 0 < e.2))

def rights (xs : List Entry) (k : Nat) : Nat :=
  xs.countP (fun e => decide (e.1 = k ∧ e.2 ≤ 0))

/-- Direct count without sorting. Each positive record contributes
the number of nonpositive records with its key. -/
def pairCount (xs : List Entry) : Nat :=
  (xs.map fun e => if 0 < e.2 then rights xs e.1 else 0).sum

private theorem perm_total {a b : List Nat} (perm : a.Perm b) : a.sum = b.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ab bc => exact ab.trans bc

theorem pairCount_perm (h : xs.Perm ys) : pairCount xs = pairCount ys := by
  have eq : rights xs = rights ys := funext fun _ => h.countP_eq _
  rw [pairCount,eq,pairCount]
  exact perm_total (h.map _)

private theorem suffix_right (xs : List Entry) (x : Entry) (k : Nat) :
    rights (xs ++ [x]) k = rights xs k + if x.1 = k ∧ x.2 ≤ 0 then 1 else 0 := by
  simp [rights,List.countP_append,List.countP_cons]

private theorem extra (xs ys : List Entry) (x : Entry) :
    (ys.map fun e => if 0 < e.2 then rights (xs ++ [x]) e.1 else 0).sum =
      (ys.map fun e => if 0 < e.2 then rights xs e.1 else 0).sum +
        if 0 < x.2 then 0 else lefts ys x.1 := by
  induction ys with
  | nil => simp [lefts]
  | cons y ys ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,suffix_right]
    have step : lefts (y::ys) x.1 = lefts ys x.1 + if y.1 = x.1 ∧ 0 < y.2 then 1 else 0 := by
      simp [lefts,List.countP_cons]
    rw [step]
    repeat' first | omega | split

theorem pairCount_push (xs : List Entry) (x : Entry) :
    pairCount (xs ++ [x]) = pairCount xs +
      if 0 < x.2 then rights xs x.1 else lefts xs x.1 := by
  rw [pairCount,List.map_append,List.sum_append,extra]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,suffix_right,pairCount]
  repeat' first | omega | split

structure Tally where
  lastKey : Nat
  leftCount : Nat
  rightCount : Nat
  total : Nat
  deriving Repr, DecidableEq

def startTally : Tally := ⟨0,0,0,0⟩

def tallyStep (t : Tally) (e : Entry) : Tally :=
  let l := if e.1 = t.lastKey then t.leftCount else 0
  let r := if e.1 = t.lastKey then t.rightCount else 0
  if 0 < e.2 then ⟨e.1,l+1,r,t.total+r⟩ else ⟨e.1,l,r+1,t.total+l⟩

theorem tallyStep_key (t : Tally) (e : Entry) : (tallyStep t e).lastKey = e.1 := by
  by_cases h : 0 < e.2 <;> simp [tallyStep,h]

structure Counted (xs : List Entry) (t : Tally) : Prop where
  sorted : ∀ e ∈ xs, e.1 ≤ t.lastKey
  left : t.leftCount = lefts xs t.lastKey
  right : t.rightCount = rights xs t.lastKey
  total : t.total = pairCount xs

theorem counted_start : Counted [] startTally :=
  ⟨(fun _ h => by cases h),rfl,rfl,rfl⟩

variable {t : Tally}

theorem Counted.push (h : Counted xs t) (next : t.lastKey ≤ x.1) :
    Counted (xs ++ [x]) (tallyStep t x) := by
  have l : (if x.1 = t.lastKey then t.leftCount else 0) = lefts xs x.1 := by
    split
    · next eq => rw [eq,h.left]
    · symm
      apply List.countP_eq_zero.mpr
      intro e he
      have lt := h.sorted e he
      simp [show e.1 ≠ x.1 by omega]
  have r : (if x.1 = t.lastKey then t.rightCount else 0) = rights xs x.1 := by
    split
    · next eq => rw [eq,h.right]
    · symm
      apply List.countP_eq_zero.mpr
      intro e he
      have lt := h.sorted e he
      simp [show e.1 ≠ x.1 by omega]
  have left : lefts (xs ++ [x]) x.1 = lefts xs x.1 + if 0 < x.2 then 1 else 0 := by
    simp [lefts,List.countP_append,List.countP_cons]
  constructor
  · intro e he
    rw [tallyStep_key]
    rcases List.mem_append.mp he with hx | hx
    · exact Nat.le_trans (h.sorted _ hx) next
    · rw [List.mem_singleton.mp hx]; exact Nat.le_refl _
  · rw [tallyStep_key,left]
    simp only [tallyStep,l]
    split <;> simp_all
  · rw [tallyStep_key,suffix_right]
    simp only [tallyStep,r]
    split <;> simp_all
  · rw [pairCount_push]
    simp only [tallyStep,l,r,h.total]
    split <;> rfl

theorem Counted.fold (h : Counted xs t) (next : ∀ e ∈ ys, t.lastKey ≤ e.1)
    (sorted : ys.Pairwise (fun a b => a.1 ≤ b.1)) :
    Counted (xs ++ ys) (ys.foldl tallyStep t) := by
  induction ys generalizing xs t with
  | nil => simpa using h
  | cons e ys ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp sorted
    have result := ih (h.push (next _ List.mem_cons_self))
      (by rw [tallyStep_key]; exact first) rest
    simpa using result

theorem counted_sorted (sorted : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    Counted xs (xs.foldl tallyStep startTally) := by
  simpa using counted_start.fold (fun _ _ => Nat.zero_le _) sorted

theorem tally_arrange (bound : ∀ e ∈ xs, e.1 < 2^w) :
    ((arrange xs w).foldl tallyStep startTally).total = pairCount xs :=
  (counted_sorted (arrange_sorted bound)).total.trans (pairCount_perm (arrange_perm xs w))

theorem pairCount_bound (xs : List Entry) : pairCount xs ≤ xs.length * xs.length := by
  have aux (ys : List Entry) :
      (ys.map fun e => if 0 < e.2 then rights xs e.1 else 0).sum ≤ ys.length * xs.length := by
    induction ys with
    | nil => simp
    | cons e ys ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      apply Nat.add_le_add ih
      split
      · exact List.countP_le_length
      · exact Nat.zero_le _
  exact aux xs

theorem Counted.bounds (h : Counted xs t) :
    t.leftCount ≤ xs.length ∧ t.rightCount ≤ xs.length ∧ t.total ≤ xs.length * xs.length := by
  rw [h.left,h.right,h.total]
  exact ⟨List.countP_le_length,List.countP_le_length,pairCount_bound xs⟩

def clipped (limit : Nat) (t : Tally) : Tally :=
  { t with total := min limit t.total }

def cappedStep (cap : Nat) (t : Tally) (e : Entry) : Tally :=
  clipped (cap+1) (tallyStep t e)

theorem cappedStep_clip (cap : Nat) (t : Tally) (e : Entry) :
    cappedStep cap (clipped (cap+1) t) e = clipped (cap+1) (tallyStep t e) := by
  by_cases pos : 0 < e.2 <;> by_cases eq : e.1 = t.lastKey <;>
    simp [cappedStep,clipped,tallyStep,pos,eq] <;> omega

theorem capped_fold (cap : Nat) (xs : List Entry) (t : Tally) :
    xs.foldl (cappedStep cap) (clipped (cap+1) t) =
      clipped (cap+1) (xs.foldl tallyStep t) := by
  induction xs generalizing t with
  | nil => rfl
  | cons e xs ih => rw [List.foldl_cons,cappedStep_clip,ih,List.foldl_cons]

theorem capped_arrange (cap : Nat) (bound : ∀ e ∈ xs, e.1 < 2^w) :
    ((arrange xs w).foldl (cappedStep cap) startTally).total = min (cap+1) (pairCount xs) := by
  have zero : clipped (cap+1) startTally = startTally := by simp [clipped,startTally]
  have eq := capped_fold cap (arrange xs w) startTally
  rw [zero] at eq
  rw [eq,clipped,tally_arrange bound]

theorem cap_test (cap : Nat) (bound : ∀ e ∈ xs, e.1 < 2^w) :
    ((arrange xs w).foldl (cappedStep cap) startTally).total ≤ cap ↔ pairCount xs ≤ cap := by
  rw [capped_arrange cap bound]
  omega

end MSSC.RAM.Flow.OrderK
