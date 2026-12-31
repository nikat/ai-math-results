import MSSC.PackIncrementStream

/-! Match all equal right keys. The count mode contributes one
interval length per left record and never traverses a hit interval. -/
namespace MSSC.Edition2.Sort
open Dense Pack

structure Matching where
  left : Nat
  b : Buckets
  ask : Fin left → Nat
  item : Fin left → Fin b.n → Nat × Int

namespace Matching
variable (w : Matching)

def interval (x : Fin w.left) := w.b.group (w.ask x)
def stream (emit : Bool) (x : Fin w.left) : List (Nat × Int) :=
  if emit then (w.interval x).map (w.item x) else [(0,↑(w.interval x).length)]

def contribution (emit : Bool) (j : Nat) (v : Nat × Int) : Int :=
  if emit then (if v.1 = j then v.2 else 0) else (if 0 = j then 1 else 0)

def answer (emit : Bool) (j : Nat) :=
  total w.left fun x => total w.b.n fun y =>
    if w.b.key y = w.ask x then contribution emit j (w.item x y) else 0

def hits :=
  total w.left fun x => total w.b.n fun y =>
    if w.b.key y = w.ask x then 1 else 0

theorem grouper {A : Type} (xs : List A) (g : A → Bool) (f : A → Int) :
    accum (xs.filter g) f = accum xs (fun y => if g y then f y else 0) := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.filter_cons]
    cases h : g y <;> simp [h,accum_cons,ih]

theorem ones {A : Type} (xs : List A) :
    accum xs (fun _ => 1) = ↑xs.length := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => rw [accum_cons,ih,List.length_cons];omega

theorem run (emit : Bool) (j : Nat) :
    (total w.left fun x => Scatter.sum (w.stream emit x) j) = w.answer emit j := by
  apply total_congr
  intro x
  have e := grouper (List.finRange w.b.n) (fun y => w.b.key y == w.ask x)
    (fun y => contribution emit j (w.item x y))
  simp only [beq_iff_eq] at e
  rw [total,← e]
  change _ = accum (w.interval x) _
  cases emit
  · by_cases h : 0 = j
    · simp [stream,Scatter.sum,h,contribution,ones]
    · simp [stream,Scatter.sum,h,contribution]
  · simp only [stream,Scatter.sum,List.map_map,Function.comp_def,accum,contribution,↓reduceIte]

theorem full :
    (total w.left fun x => ↑(w.interval x).length) = w.hits := by
  apply total_congr
  intro x
  rw [← ones,interval,Buckets.group,grouper]
  simp only [beq_iff_eq]
  rfl

def price (emit : Bool) := w.b.n + fee w.left (fun x => (w.stream emit x).length)

theorem fee_eq_total {n : Nat} (f : Fin n → Nat) :
    (↑(fee n f) : Int) = (total n fun i => ↑(f i)) + ↑n := by
  rw [fee,of_fn]
  generalize h : List.finRange n = xs
  have ht := congrArg List.length h
  rw [List.length_finRange] at ht
  rw [total,h]
  conv => rhs;rhs;rw [ht]
  clear h ht
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,accum_cons,List.length_cons]
    omega

theorem cost (emit : Bool) :
    (↑(w.price emit) : Int) = ↑w.b.n + (if emit then ↑w.left+w.hits else 2*↑w.left) := by
  rw [price,Int.natCast_add,fee_eq_total]
  cases emit
  · simp only [stream,Bool.false_eq_true,↓reduceIte,List.length_singleton,Int.natCast_one,
      total,ones,List.length_finRange]
    omega
  · simp only [stream,↓reduceIte,List.length_map,full]
    omega

end Matching
end MSSC.Edition2.Sort
