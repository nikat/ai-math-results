import DualColoring.DirectFastPeel

/-!
# Scheduling the deterministic and algebraic branches

Setup determines the tape shape. It compacts the complement support and
materializes its adjacency matrix before any dense table computation.
Graph phases are charged in terms of the original order alone.
-/

namespace DualColoring.Direct.Fast
open Circuit Sieve
open Uniform (Work tick)

def greedy : Nat → List Edge → Work Blocks
  | 0, _ => tick 4 []
  | _+1, [] => tick 4 []
  | k+1, e::es => do
    let p ← greedy k (after e es)
    tick (64*(es.length+1)) ([e.1,e.2]::p)

theorem greedy_val (k : Nat) (es : List Edge) :
    (greedy k es).val = Direct.greedy k es := by
  induction k generalizing es with
  | zero => rfl
  | succ k ih =>
    cases es <;> simp [greedy,Direct.greedy,ih]

theorem greedy_cost (k : Nat) (es : List Edge) :
    (greedy k es).cost ≤ 4+k*(64*es.length) := by
  induction k generalizing es with
  | zero => simp [greedy]
  | succ k ih =>
    cases es with
    | nil => simp [greedy]
    | cons e es =>
      rw [greedy,Uniform.bind_cost,Uniform.tick_cost,List.length_cons,Nat.succ_mul k,
        ← Nat.add_assoc]
      have le := (after_sub e es).length_le
      exact Nat.add_le_add_right (Nat.le_trans (ih _) (Nat.add_le_add_left
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))) _)) _

def greedyCap (n : Nat) := 4+n*(64*(n*n))

theorem greedy_bound (X : Input) :
    (greedy X.t (edges X.reduced X.N)).cost ≤ greedyCap X.n := by
  have a : X.t ≤ X.n := Nat.le_trans X.rank X.order
  have b : (edges X.reduced X.N).length ≤ X.n*X.n := Nat.le_trans
    (List.length_filter_le _ _) (Nat.le_trans (RAM.names_le X.N) (Nat.mul_le_mul X.order X.order))
  exact Nat.le_trans (greedy_cost _ _) (Nat.add_le_add_left
    (Nat.mul_le_mul a (Nat.mul_le_mul_left _ b)) _)

/-- An allowance for a graph pass. It covers building an induced matrix
through two lists of labels, scanning a list of edges at each vertex,
or expanding and verifying a partition. -/
def graphPass (n : Nat) := 4096*(n+1)^3

structure Schedule (α : Type) where
  width : Nat
  draws : Nat
  run : List Nat → Work (Option α)

variable {α : Type}

def Schedule.spec (P : Schedule α) : Experiment α :=
  ⟨P.width,P.draws,fun xs => (P.run xs).val⟩

def fixed (ans : Option α) : Schedule α := ⟨0,0,fun _ => tick 4 ans⟩

theorem fixed_spec (ans : Option α) : (fixed ans).spec = deterministic ans := rfl

def dense (n N : Nat) (W : List Nat) (K : Kernel) : Schedule Blocks :=
  let A := materialize K
  ⟨width (degree A),A.t,fun xs => do
    let opt ← sample A xs
    tick (graphPass n) (opt.map fun p => complete N (relist W p))⟩

theorem dense_spec (n N : Nat) (W : List Nat) (K : Kernel) :
    (dense n N W K).spec = transform (algebra K) (fun p => some (complete N (relist W p))) := by
  simp only [dense,Schedule.spec,Uniform.bind_val,Uniform.tick_val,materialize_eq,
    sample_val,algebra,transform]
  congr 1
  funext xs
  cases Direct.sample K xs <;> rfl

def prepare (n r : Nat) (G : Graph) (N t : Nat)
    (deg : ∀ v, v<N → G.complement.degree (List.range N) v < t) : Work (Schedule Blocks) :=
  if t = 0 then tick (graphPass n) (fixed (some []))
  else if r = 0 then tick (graphPass n) (fixed none)
  else
    let E := edges G N
    if E.length < t then tick (graphPass n) (fixed none)
    else if limit t < E.length then do
      let p ← greedy t E
      tick (2*graphPass n) (fixed (some (complete N p)))
    else
      let W := supportFrom N E
      if h : t ≤ W.length then
        let K : Kernel := ⟨G.relabel W,W.length,t,h,support_degree deg⟩
        tick (3*graphPass n) (dense n N W K)
      else tick (2*graphPass n) (fixed none)

variable (X : Input)

abbrev prepared := prepare X.n X.r X.reduced X.N X.t X.degree

theorem prepared_spec : (prepared X).val.spec = residual X := by
  unfold prepared prepare residual
  split
  · rfl
  split
  · rfl
  dsimp only
  split
  · rfl
  split
  · simp only [Uniform.bind_val,Uniform.tick_val,greedy_val,fixed_spec]
  unfold support
  split
  · exact dense_spec _ _ _ _
  rfl

theorem prepared_setup : (prepared X).cost ≤ 3*graphPass X.n + greedyCap X.n := by
  have := greedy_bound X
  unfold prepared prepare
  dsimp only
  split
  · rw [Uniform.tick_cost]; omega
  split
  · rw [Uniform.tick_cost]; omega
  split
  · rw [Uniform.tick_cost]; omega
  split
  · rw [Uniform.bind_cost,Uniform.tick_cost]; omega
  split <;> rw [Uniform.tick_cost] <;> omega

theorem prepared_run {xs : List Nat} (len : xs.length = (prepared X).val.draws) :
    ((prepared X).val.run xs).cost ≤ 4+graphPass X.n+algebraCap X.k := by
  revert len
  unfold prepared prepare
  split
  · intro _; change 4 ≤ _; omega
  split
  · intro _; change 4 ≤ _; omega
  dsimp only
  split
  · intro _; change 4 ≤ _; omega
  next lo =>
    split
    · intro _; change 4 ≤ _; omega
    next hi =>
      split
      next h =>
        intro len
        let K := compress X.reduced X.N X.t X.degree h
        have e : M K = (edges X.reduced X.N).length := compress_size _ _ _ _ _
        have sm : K.N ≤ 2*M K := by rw [e]; exact support_bound _ _
        have pos : 0 < K.t := by change 0<X.t; omega
        simp only [Uniform.tick_val,dense,materialize_eq] at len
        have a := sample_cap K pos X.parameter sm (by rw [e]; exact Nat.le_of_not_gt lo)
          (by rw [e]; exact Nat.le_of_not_gt hi) len
        simp only [Uniform.tick_val,dense,materialize_eq,Uniform.bind_cost,Uniform.tick_cost]
        exact Nat.le_trans (Nat.add_le_add_right a (graphPass X.n)) (by omega)
      intro _; change 4 ≤ _; omega

end DualColoring.Direct.Fast
