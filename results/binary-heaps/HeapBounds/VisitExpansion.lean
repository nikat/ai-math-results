import HeapBounds.VisitPrice
import HeapBounds.Plans

/-!
# From the concrete switches to two signed rows

At every height above five the word table can be evaluated by
scattering to a left marginal and a right marginal. The underlying
selected pair law is allowed to correlate the two children.
-/
namespace HeapBounds.Truncation.Concrete
open Guard.Law Guard.Mark Guard.Letter Routing.Sparse
noncomputable section

namespace Machine
variable {S : Type} {v c k : ℕ} {F : ℝ} (M : Machine S v c)
  (hv : v ≤ visitBound k) (hc : (c:ℝ) ≤ F)

theorem fromLaw_total (d : Dist S) (w : Routing.Word) :
    (M.fromLaw hv hc d).total w = d.eval (fun z => M.quote z (letters w)) := by
  simp only [fromLaw,ledger,Visits.total,Step.price,quote,letter_round,
    zero_add,Dist.add]

theorem formed_total (x : Step S v) (w : Routing.Word) :
    (M.formed hv hc x).total w = x.price (fun z => M.quote z (letters w)) := by
  simp only [formed,ledger,Visits.total,Step.price,quote,letter_round,Dist.add,add_assoc]

end Machine

namespace Level
variable {n v c p : ℕ} (a : Level n v c p) (ne : IsEmpty a.Pending) (hn : 1 < n)

def joined : Machine a.Next (v+2+1) (c+c+p) :=
  (a.upper ne).machine ⟨fun r => Empty.elim r⟩

theorem close_project (h : 1 < n) (w : Guard.Word) :
    (fun z => (a.joined ne).quote z w) = a.predict ne w := funext (a.projection ne h w)

def mixed (d : Dist a.Pair) (w : Guard.Word) (alt : Bool) :=
  (a.initial d alt).eval (a.predict ne w)

def selectedPrice (d : Dist a.Pair) (b : Bool) (w : Guard.Word) :=
  d.eval (fun x => a.pay ne (.inl (if b then x.2 else x.1)) w)

include hn in
theorem form_cost (d : Dist a.Pair) (w : Guard.Word) (alt : Bool) :
    (a.form d alt).price (a.predict ne w) =
      a.mixed ne d (.L::w) alt - 1/((2*n+1:ℕ):ℝ) := by
  let b := a.selected d alt
  have he : (fun x => ((a.upper ne).vacant true x).price (a.predict ne w)) =
      (fun x => a.predict ne (.L::w) (.inl x) - 1/((2*n+1:ℕ):ℝ)) := by
    funext x
    erw [vacancy]
    exact congrArg (· - 1/((2*n+1:ℕ):ℝ)) (a.known_price ne hn w x .L)
  change (Step.sample b (fun x => (a.upper ne).vacant true x)).price (a.predict ne w) =
      b.eval (fun x => a.predict ne (.L::w) (.inl x)) - _
  have sample {S T : Type} {m : ℕ} (b : Dist S) (f : S → Step T m) (g : T → ℝ) :
      (Step.sample b f).price g = b.eval (fun x => (f x).price g) := by
    simp only [Step.price,Step.sample,Dist.bind,Dist.add]
  erw [sample,he,Dist.sub,Dist.const]

include hn in
theorem change_scalar (x : a.Pair) (w : Guard.Word) :
    1 + (a.choice true x).eval (fun t => a.predict ne w (.inl t)) -
      (a.choice false x).eval (fun t => a.predict ne w (.inl t)) =
    Guard.change n w (a.pay ne (.inl x.1)) (a.pay ne (.inl x.2)) := by
  have he : 1 - ((n-1:ℕ):ℝ)/((2*n-1:ℕ):ℝ) = (n:ℝ)/(2*n-1) := by
    have h : (1:ℝ) < n := by exact_mod_cast hn
    have nz : 2*(n:ℝ)-1 ≠ 0 := by linarith
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
    push_cast
    rw [eq_div_iff nz,sub_mul,div_mul_cancel₀ _ nz]
    ring
  simp only [choice,ite_true,Bool.false_eq_true,ite_false,Dist.point,Dist.mix,Prob.combine,
    Prob.ratio,predict,residual,side,Guard.change,Regroup.guardDelta,he]
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

theorem average_cost {S : Type} (d : Dist S) (w : Guard.Word) (t : Guard.Mark)
    (f g : S → Guard.Price) :
    d.eval (fun x => Guard.cost n w t (f x) (g x)) =
      Guard.cost n w t (fun u => d.eval (fun x => f x u))
        (fun u => d.eval (fun x => g x u)) := by
  simp only [Guard.separate,Dist.add,Dist.const,Dist.exchange]

include hn in
theorem change_mixed (d : Dist a.Pair) (w : Guard.Word) :
    1 + a.mixed ne d w true - a.mixed ne d w false =
    Guard.change n w (a.selectedPrice ne d false) (a.selectedPrice ne d true) := by
  have h := congrArg d.eval (funext fun x => a.change_scalar ne hn x w)
  simp only [Dist.sub,Dist.add,Dist.const] at h
  change _ = Guard.change n w (fun u => d.eval (fun x => a.pay ne (.inl x.1) u))
    (fun u => d.eval (fun x => a.pay ne (.inl x.2) u))
  simp only [Guard.change,Regroup.guardDelta,Dist.add,Dist.sub,Dist.const,Dist.mul,
    average_cost] at h
  exact h

variable {k : ℕ} (hv : v+2+1 ≤ visitBound k) (hc : ((c+c+p:ℕ):ℝ) ≤ finishBound k)

def index : Guard.Phase → ℕ
  | .formation => 0
  | .firstVisit => 1

def switchAt (d : Dist a.Pair) (s : Guard.Phase) : Switch k (index s) :=
  match s with
  | .formation => (a.joined ne).merge hv hc (a.form d)
  | .firstVisit => (a.joined ne).first hv hc (a.initial d)

include hn in
theorem diff (d : Dist a.Pair) (s : Guard.Phase) (w : Routing.Word) :
    (a.switchAt ne hv hc d s).diff w =
    Guard.charge n (a.selectedPrice ne d false) (a.selectedPrice ne d true) s (letters w) := by
  cases s with
  | formation =>
    simp only [switchAt,Switch.diff,Machine.merge,Machine.formed_total,index,a.close_project ne hn,
      a.form_cost ne hn,Guard.charge]
    have ht : Switch.test 0 w = 1 := by cases w <;> simp [Switch.test]
    rw [ht,← a.change_mixed ne hn]
    ring
  | firstVisit =>
    simp only [switchAt,Switch.diff,Machine.first,Machine.fromLaw_total,index,a.close_project ne hn]
    cases w with
    | nil =>
      have e : a.predict ne [] = a.finishNext := by
        funext z
        rw [← a.close_project ne hn]
        simp [joined,Machine.quote,Machine.charge,Machine.close,machine,upper]
      rw [show letters [] = [] from rfl,e,a.same_finish]
      simp [Switch.test,Guard.charge]
    | cons b w =>
      have ht : Switch.test 1 (b::w) = 1 := by simp [Switch.test]
      rw [ht]
      exact a.change_mixed ne hn _ _

def table (k : ℕ) : Guard.Law Guard.Word :=
  (sparseRun k 13).map fun e => ((e.2:ℝ)/2^112,letters e.1)

include hn in
theorem prices (d : Dist a.Pair) (s : Guard.Phase) :
    ((sparseRun k 13).map (fun e => (e.2:ℝ)/2^112 * (a.switchAt ne hv hc d s).diff e.1)).sum =
    Guard.priceChange n s (table k) (a.selectedPrice ne d false) (a.selectedPrice ne d true) := by
  simp only [table,Guard.priceChange,Guard.Law.eval,List.map_map,Function.comp_def,a.diff ne hn]

include hn in
theorem expand (d : Dist a.Pair) (s : Guard.Phase) :
    ((sparseRun k 13).map (fun e => (e.2:ℝ)/2^112 * (a.switchAt ne hv hc d s).diff e.1)).sum =
    Guard.rootPrice n s (table k) +
      eval (Guard.childLaw n s (table k) false) (a.selectedPrice ne d false) +
      eval (Guard.childLaw n s (table k) true) (a.selectedPrice ne d true) := by
  rw [a.prices ne hn]
  exact (Guard.marginal_prices hn _ _).2.2 _ _

theorem selected_bound (d : Dist a.Pair) (i : Bool) (z : Guard.Law Guard.Word)
    (cap : v+1+c ≤ 274) : Guard.Prefix.Bounded z (a.selectedPrice ne d i) := by
  intro w _
  induction w using List.reverseRecOn with
  | nil => norm_num [Guard.Prefix.delta]
  | append_singleton w b _ =>
    rw [Guard.Prefix.delta,List.dropLast_concat,selectedPrice,selectedPrice,← Dist.sub,abs_le]
    apply d.bounds
    intro x
    let t : a.S := .inl (if i then x.2 else x.1)
    let M := a.machine ne
    have h := M.extra (w.map letter) (letter b) t
    have f := M.complete (w.map letter) t
    have g := M.complete (w.map letter ++ [letter b]) t
    have u : ((v+1:ℕ):ℝ) + c ≤ 274 := by exact_mod_cast cap
    simp only [Set.mem_Icc] at h f g
    change M.quote t (w ++ [b]) - M.quote t w ∈ _
    simp only [Machine.quote,List.map_append,List.map_cons,List.map_nil,Set.mem_Icc]
    constructor <;> linarith

def row (hn : 1 < n) (cap : v+1+c ≤ 274) (d : Dist a.Pair)
    (s : Guard.Phase) (k : ℕ) (scale : ℝ) (i : Bool) : Guard.Prefix.Row :=
  ⟨Guard.childLaw n s (table k) i, a.selectedPrice ne d i, scale,
    Guard.childLaw_mass hn _ _ _,a.selected_bound ne d i _ cap⟩

private theorem sum_two (f : Fin 2 → ℝ) : ∑ i, f i = f 0 + f 1 := by
  have eq : (Finset.univ : Finset (Fin 2)) = {0,1} := by decide
  rw [eq,Finset.sum_insert (by decide),Finset.sum_singleton]

/-- An expansion stopping after one level. For deeper prefix
reductions the uncut equation expand can instead be iterated with
Guard.descend before choosing the rows. -/
def oneLevel (hn : 1 < n) (cap : v+1+c ≤ 274) (d : Dist a.Pair)
    (s : Guard.Phase) {scale bound : ℝ}
    (ok : |scale| * (Guard.Prefix.variation (Guard.childLaw n s (table k) false) +
      Guard.Prefix.variation (Guard.childLaw n s (table k) true)) ≤ bound / 10^28) :
    TermCheck.Plan (a.switchAt ne hv hc d s) scale bound where
  roots := [scale * Guard.rootPrice n s (table k)]
  size := 2
  rows i := a.row ne hn cap d s k scale (decide (i.val = 1))
  expand := by
    rw [a.expand ne hn,sum_two]
    change _ = [scale * Guard.rootPrice n s (table k)].sum +
      ((a.row ne hn cap d s k scale false).full + (a.row ne hn cap d s k scale true).full)
    simp only [Guard.Prefix.Row.full,row,List.sum_cons,List.sum_nil]
    ring
  budget := by
    rw [sum_two]
    rw [mul_add] at ok
    exact ok

end Level

end
end HeapBounds.Truncation.Concrete

#print axioms HeapBounds.Truncation.Concrete.Level.expand
#print axioms HeapBounds.Truncation.Concrete.Level.selected_bound
#print axioms HeapBounds.Truncation.Concrete.Level.oneLevel
