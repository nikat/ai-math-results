import MSSC.SweepTick

/-! An iteration reads its countdown from memory. Only the prefix
below y survives between batches. The input streams may be overwritten. -/
namespace MSSC.RAM.Flow.SweepK
open CollectK

variable {δ : Type} {H W x y V r d j : Nat} {m t v : Mem} {R : Nat → Prop}
    {body : Cmd} {tasks : List δ} {jobs : δ → List Request} {cost : δ → Nat}
    {xs ys : List Request}

def zone (y j : Nat) :=
  j < 2 ∨ j = 8 ∨ j = 9 ∨ j = 32 ∨ 40 ≤ j ∧ j ≤ 42 ∨ j = 46 ∨
  50 ≤ j ∧ j ≤ 63 ∨ 80 ≤ j ∧ j < y

def Targets (y : Nat) (xs : List Request) := ∀ e ∈ xs, 80 ≤ e.dst ∧ e.dst < y

def Delta (y : Nat) (m t : Mem) (xs : List Request) :=
  ∀ j, zone y j → t j = m j + ↑(owed xs j)

def Clear (R : Nat → Prop) (xs : List Request) := ∀ e ∈ xs, ¬ R e.dst

structure Cursor (x V d r : Nat) (m : Mem) : Prop where
  zero : m 2 = 0
  unit : m 3 = 1
  modulus : m 46 = V
  base : m 49 = x
  saved : m (x-9) = d
  count : m (x-8) = r

def Runs (body : Cmd) (H W x y V d : Nat) (R : Nat → Prop) (v : Mem)
    (r : Nat) (xs : List Request) (price : Nat) :=
  ∀ m, Cursor x V d r m → ScoreK.Anchor (BundleK.fixed R) v m → Enough W m xs →
    ∃ t l, l ≤ price ∧ Eval H W body m t l ∧ Cursor x V d r t ∧ Delta y m t xs

def Schedule (body : Cmd) (H W x y V d : Nat) (R : Nat → Prop) (v : Mem)
    (tasks : List δ) (jobs : δ → List Request) (cost : δ → Nat) :=
  ∀ a as, (a::as) <:+ tasks → Runs body H W x y V d R v (as.length+1) (jobs a) (cost a)

theorem Delta.frame (step : Delta y m t xs) (ok : zone y j)
    (off : ∀ e ∈ xs, j ≠ e.dst) : t j = m j := by
  rw [step j ok,owed_absent _ _ off,Int.natCast_zero,Int.add_zero]

theorem Delta.anchor (step : Delta y m t xs)
    (sub : ∀ j, BundleK.fixed R j → zone y j) (off : Clear R xs)
    (anc : ScoreK.Anchor (BundleK.fixed R) v m) :
    ScoreK.Anchor (BundleK.fixed R) v t := by
  intro j hj
  apply Eq.trans _ (anc _ hj)
  apply step.frame (sub _ hj)
  intro e he eq
  exact off _ he (eq ▸ hj.1)

theorem Delta.append (first : Delta y m v xs) (second : Delta y v t ys) :
    Delta y m t (xs ++ ys) := by
  intro j hj
  rw [second _ hj,first _ hj,owed_append,Int.natCast_add,Int.add_assoc]

theorem Delta.more (first : Delta y m t xs) (later : Targets y ys)
    (room : Enough W m (xs ++ ys)) : Enough W t ys :=
  room.next (fun e he => first _ (by have := later e he; unfold zone; omega))

theorem Schedule.tail {a : δ} (plan : Schedule body H W x y V d R v (a::tasks) jobs cost) :
    Schedule body H W x y V d R v tasks jobs cost :=
  fun b bs h => plan b bs (h.trans (List.suffix_cons ..))

end MSSC.RAM.Flow.SweepK
