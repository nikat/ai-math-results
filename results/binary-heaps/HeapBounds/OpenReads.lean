import HeapBounds.OpenDispatch

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Propagate a high prefix to a single open low transition. -/
open High

def line (m k : ℕ) : Guard.Word := word m ++ .L :: word k
def quote (m k : ℕ) (x : thirtyOne.Directed) :=
  run5.quote (.inl x) (line m k)

theorem tick (m k : ℕ) (x : thirtyOne.Directed) :
    quote (m+1) k x = (unsealed.knownH true x).price
      (fun z => run5.quote z (line m k)) := by
  unfold quote line word
  rw [List.replicate_succ,List.cons_append,Machine.price]
  rfl

theorem plain_run (m k : ℕ) (x y : thirtyOne.Known) :
    quote m k (.d (.inl x) (.inl y)) =
      m+(1+k+62*gap k+2*run (k+1+m) x+run (1+m) x+
        30*(W m k x+W m 0 x)+31*run k y+32*run 0 y)/63 := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_add,Nat.add_zero]
    exact plain k x y
  | succ m ih =>
    rw [tick]
    change high x + (1:ℕ) +
      (next x).eval (fun z => quote m k (.d (.inl z) (.inl y))) = _
    rw [funext ih,← Nat.add_assoc (k+1) m 1,← Nat.add_assoc 1 m 1,run_next (k+1+m),run_next (1+m),W_next,W_next]
    simp only [div_eq_inv_mul,Dist.add,Dist.mul,Dist.const]
    push_cast
    ring

theorem first_run (m k : ℕ) (x y : thirtyOne.Known) :
    quote m k (.e false x (.inl y)) =
      m+(1+63*k+2*run (k+1+m) x+61*W m k x+63*run 0 y)/63 := by
  induction m generalizing x with
  | zero =>
    simp only [Nat.cast_zero,zero_add,Nat.add_zero]
    exact guardedA k x y
  | succ m ih =>
    rw [tick]
    change high x + (1:ℕ) +
      (next x).eval (fun z => quote m k (.e false z (.inl y))) = _
    rw [funext ih,← Nat.add_assoc (k+1) m 1,run_next (k+1+m),W_next]
    simp only [div_eq_inv_mul,Dist.add,Dist.mul,Dist.const]
    push_cast
    ring

theorem second_run (m k : ℕ) (x y : thirtyOne.Known) :
    quote m k (.e true y (.inl x)) =
      2*m+(3+65*k+2*run (k+1+m) y+2*run 0 x+61*run k x+
        (61/31)*(run (1+m) y+30*W m 0 y))/63 := by
  induction m generalizing y with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_add,Nat.add_zero]
    exact guardedB k x y
  | succ m ih =>
    rw [tick]
    change (thirtyOne.J true y).fee + (2:ℕ) + (1:ℕ) +
      (next y).eval (fun z => quote m k (.e true z (.inl x))) = _
    rw [funext ih,← Nat.add_assoc (k+1) m 1,← Nat.add_assoc 1 m 1,run_next (k+1+m),run_next (1+m),W_next]
    simp only [div_eq_inv_mul,Dist.add,Dist.mul,Dist.const,high]
    push_cast
    ring

def win (m k : ℕ) := first5.eval fun t => W m k t.1
def lose (m : ℕ) := first5.eval fun t => W m 0 t.2

theorem control_run (m k : ℕ) :
    plainCost (thirtyOne.initial first5 false) (line m k) =
    m+(1+k+62*gap k+2*A (k+1+m)+A (1+m)+
        30*(win m k+win m 0)+31*B k+32*B 0)/63 := by
  change first5.eval (fun t => quote m k (.d (.inl t.1) (.inl t.2))) = _
  simp only [plain_run,div_eq_inv_mul,Dist.add,Dist.mul,Dist.const,A,B,win]

theorem guard_run (m k : ℕ) :
    plainCost (thirtyOne.initial first5 true) (line m k) =
    (30*(m+(1+63*k+2*A (k+1+m)+61*win m k+63*B 0)/63)+
     31*(2*m+(3+65*k+2*B (k+1+m)+2*A 0+61*A k+
        (61/31)*(B (1+m)+30*lose m))/63))/61 := by
  change first5.eval (fun t => (Prob.ratio 30 61 (by decide)).combine
    (quote m k (.e false t.1 (.inl t.2))) (quote m k (.e true t.2 (.inl t.1)))) = _
  simp only [first_run,second_run,div_eq_inv_mul,Prob.ratio,Prob.combine,Dist.add,Dist.mul,
    Dist.const,A,B,win,lose]
  push_cast
  ring

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
