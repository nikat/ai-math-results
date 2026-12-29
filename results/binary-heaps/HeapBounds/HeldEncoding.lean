import HeapBounds.HeldTrace
import HeapBounds.Paid31

/-!
# Reading the concrete marked output in the visit ledger

The deferred triple of a seven is the pending state of level three.
The open child of either guard is directed, as required for a guarded
state. The amount charged for final settlement by the ledger agrees
with the number of tests paid by the comparison tree on each input.
-/
namespace HeapBounds.HeldVisit.Encoding
open HeapBounds.Shuffle HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Truncation.Concrete
noncomputable section

def read3 : Heap → triple.S
  | .node _ .D _ _ => .inl ()
  | _ => .inr ()

def read7 : Heap → seven.S
  | .node _ .D a b => triple.dir (read3 a) (read3 b)
  | .node _ .Q _ b => .inr (.q () (read3 b))
  | .node _ _ a b => triple.unknown (read3 a) (read3 b)
  | .tip _ => Boundary.sevenOf 2

def read15 : Heap → fifteen.S
  | .node _ .D a b => seven.dir (read7 a) (read7 b)
  | .node _ _ a b => seven.unknown (read7 a) (read7 b)
  | .tip _ => Boundary.code 0

def open15 : Heap → fifteen.Known
  | .node _ _ a b => .d (read7 a) (read7 b)
  | .tip _ => Boundary.held

def read31 : Heap → thirtyOne.S
  | .node _ .D a b => fifteen.dir (read15 a) (read15 b)
  | .node _ .E0 a b => .inl (.e false (open15 a) (read15 b))
  | .node _ .E1 a b => .inl (.e true (open15 a) (read15 b))
  | .node _ _ a b => fifteen.unknown (read15 a) (read15 b)
  | .tip _ => fifteen.dir (Boundary.code 0) (Boundary.code 0)

theorem open_eq {a : Heap} (t : openDirected a) :
    (Sum.inl (open15 a) : fifteen.S) = read15 a := by
  cases a with
  | tip => exact False.elim t
  | node _ m _ _ =>
    change m = .D at t
    subst m; rfl

theorem pending_finish (t : triple.S) :
    seven.finish (.inr (.q () t)) = 1 := by
  change (triple.clear false ()).price triple.finish + triple.finish t = _
  have z : triple.finish t = 0 := rfl
  have f : (triple.clear false ()).out.eval triple.finish = 0 :=
    Dist.const (triple.clear false ()).out 0
  rw [Step.price,z,f,add_zero,add_zero]
  change (Prob.reciprocal 3).combine (0 + (1:ℕ)) (0 + (1:ℕ)) = 1
  norm_num [Prob.combine,Prob.reciprocal]

variable {v : Val} {a b : Heap}

theorem zero3 (c : Valid v 1 a) : debt a = 0 := by
  cases c with
  | @node a b _ _ m h j _ _ t =>
    cases h
    cases j
    have ne : m ≠ .Q := by intro e; subst m; exact t
    simp [debt,ne]

theorem price7 (c : Valid v 2 a) : seven.finish (read7 a) = (debt a : ℝ) := by
  cases c with
  | @node a b r _ m h j _ _ t =>
    have ne : m ≠ .Q := by intro e; subst m; exact t
    rw [debt,ite_eq_right ne,zero3 h,zero3 j]
    cases m <;> try contradiction
    all_goals change (0:ℝ) + 0 = _; norm_num
  | @due x a b _ j _ =>
    change seven.finish (.inr (.q () (read3 b))) = _
    rw [pending_finish,debt,zero3 j]
    norm_num

theorem price15 (c : Valid v 3 a) : fifteen.finish (read15 a) = (debt a : ℝ) := by
  cases c with
  | @node a b r _ m h j _ _ t =>
    have ne : m ≠ .Q := by intro e; subst m; exact t
    rw [debt,ite_eq_right ne,Nat.cast_add,← price7 h,← price7 j]
    cases m <;> rfl

theorem price31 (c : Valid v 4 a) : thirtyOne.finish (read31 a) = (debt a : ℝ) := by
  cases c with
  | @node a b r _ m h j _ _ t =>
    have ne : m ≠ .Q := by intro e; subst m; exact t
    rw [debt,ite_eq_right ne,Nat.cast_add,← price15 h,← price15 j]
    cases m with
    | U | D | Q => rfl
    | E0 | E1 =>
      have dir : openDirected a := t.2.2.2
      rw [← open_eq dir]
      rfl

variable {i : Inventory31} (lab : i.labels.Perm (List.range 31))

def lawCharge (f : thirtyOne.S → ℝ) := charge lab (fun _ t => f (read31 t))

theorem settlement_exact :
    mean 31 (HeldVisit.complete i) =
      mean 31 (HeldVisit.program i finish) + lawCharge lab thirtyOne.finish := by
  rw [settlement_charge lab,lawCharge,charge,charge]
  simp only [price31 (actualRun lab _).valid]

theorem pointwise (σ : Ranks 31) :
    ((HeldVisit.complete i).cost (value σ) : ℝ) =
    (HeldVisit.program i finish).cost (value σ) +
      thirtyOne.finish (read31 (actualRun lab σ).output) := by
  rw [price31 (actualRun lab σ).valid,HeldVisit.complete,(actualRun lab σ).exact_charge,
    (settlement (actualRun lab σ).valid).cost,Nat.cast_add]

/-- Arbitrary normalized sets of rank assignments can be used here,
including the subset selected by the observed allocation. -/
def rankSet (s : Finset (Ranks 31)) (hs : s.Nonempty) : Truncation.Concrete.Dist (Ranks 31) where
  eval f := (∑ σ ∈ s, f σ) / s.card
  bounds := by
    intro a b f h
    have pos : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
    constructor
    · apply (le_div_iff₀ pos).mpr
      rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ => (h i).1
    · apply (div_le_iff₀ pos).mpr
      rw [mul_comm,← nsmul_eq_mul,← Finset.sum_const]
      exact Finset.sum_le_sum fun i _ => (h i).2
  mul c f := by rw [← Finset.mul_sum,mul_div_assoc]
  sub f g := by rw [Finset.sum_sub_distrib,sub_div]

def actualStep (s : Finset (Ranks 31)) (hs : s.Nonempty) : Step thirtyOne.S 17 where
  out := (rankSet s hs).map fun σ => read31 (actualRun lab σ).output
  fee := (rankSet s hs).eval fun σ => (actualRun lab σ).visitLog.length
  cap := (rankSet s hs).bounds fun σ => by
    have h := (actualRun lab σ).tests
    exact ⟨Nat.cast_nonneg _,by exact_mod_cast h.trans (by decide : 16 ≤ 17)⟩

/-- A continuation price and the charges from both insertions are
evaluated on the very same rank assignment. -/
theorem joint_actual (s : Finset (Ranks 31)) (hs : s.Nonempty) (f : thirtyOne.S → ℝ) :
    (actualStep lab s hs).price f = (rankSet s hs).eval (fun σ =>
      ((actualRun lab σ).visitLog.length : ℝ) + f (read31 (actualRun lab σ).output)) := by
  rw [Dist.add]
  rfl

theorem exact_partition (s : Finset (Ranks 31)) (hs : s.Nonempty) :
    (rankSet s hs).eval (fun σ => ((HeldVisit.complete i).cost (value σ) : ℝ)) =
      (rankSet s hs).eval (fun σ => ((actualRun lab σ).buildLog.length : ℝ)) +
      (actualStep lab s hs).price thirtyOne.finish := by
  rw [joint_actual,← Dist.add]
  apply congrArg (rankSet s hs).eval
  funext σ
  rw [(actualRun lab σ).exact_debt,price31 (actualRun lab σ).valid,
    Nat.cast_add,Nat.cast_add,add_assoc]

end
end HeapBounds.HeldVisit.Encoding
#print axioms HeapBounds.HeldVisit.Encoding.price31
#print axioms HeapBounds.HeldVisit.Encoding.pointwise
#print axioms HeapBounds.HeldVisit.Encoding.settlement_exact
#print axioms HeapBounds.HeldVisit.Encoding.exact_partition
