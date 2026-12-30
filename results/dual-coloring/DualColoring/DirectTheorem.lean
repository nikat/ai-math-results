import DualColoring.DirectOutput

/-!
# Constructive Dual Coloring on single fair bits

The complete theorem joins the semantic experiment, the finite output
map, the exact bit width, a strict one-sided error bound, and the work
of the very same program. The graph and parameter terms are additive.
This is a table and graph pass cost model. The previous machine theorem
remains a separate result for the earlier decision program.
-/

namespace DualColoring.Direct
open Fast
open Uniform (Work)

variable (X : Input)

abbrev edgeCount := (edges X.reduced X.N).length

def randomCase : Prop :=
  0<X.t ∧ 0<X.r ∧ X.t ≤ edgeCount X ∧ edgeCount X ≤ limit X.t ∧
    X.t ≤ (support X.reduced X.N).length

instance : Decidable (randomCase X) := by unfold randomCase; infer_instance

def shape := ((program X).val.draws,(program X).val.width)

theorem shape_eq : shape X =
    if randomCase X then (X.t,width (X.t*edgeCount X)) else (0,0) := by
  have h : shape X = ((algorithm X).draws,(algorithm X).width) :=
    congrArg (fun e : Experiment Colors => (e.draws,e.width)) (program_spec X)
  rw [h]
  unfold algorithm transform
  dsimp only
  unfold residual
  split
  · rw [ite_eq_right (by unfold randomCase; omega)]; rfl
  split
  · rw [ite_eq_right (by unfold randomCase; omega)]; rfl
  dsimp only
  split
  · rw [ite_eq_right (by unfold randomCase edgeCount; omega)]; rfl
  split
  · rw [ite_eq_right (by unfold randomCase edgeCount; omega)]; rfl
  split
  next enough =>
    rw [ite_eq_left (by unfold randomCase edgeCount; omega)]
    simp only [transform,algebra,degree,compress_size,edgeCount]
    rfl
  rw [ite_eq_right (by unfold randomCase; omega)]
  rfl

def fairBits := (shape X).1 * (shape X).2

theorem fairBits_eq : fairBits X =
    if randomCase X then X.t * width (X.t * edgeCount X) else 0 := by
  rw [fairBits,shape_eq]
  split <;> rfl

theorem fairBits_bound : fairBits X ≤ bitLimit X.k := by
  rw [fairBits_eq]
  split
  next h => exact kernel_bits h.1 X.parameter h.2.2.1 h.2.2.2.1
  exact Nat.zero_le _

theorem fairBits_comparison :
    fairBits X ≤ 2*(X.t-1)*width (X.t*(X.t-1)) := by
  rw [fairBits_eq]
  split
  next h => exact exact_bits h.1 h.2.2.1 h.2.2.2.1
  exact Nat.zero_le _

theorem draws_bound : (program X).val.draws ≤ X.k := by
  change (shape X).1 ≤ _
  rw [shape_eq]
  split
  · exact X.parameter
  exact Nat.zero_le _

def readCost (t c : Nat) := 32*(t*c+t+1)

/-- A complete trial. Preparation is executed once, before reading the
requested number of bits. The probability space is never enumerated. -/
def execute (bs : List Bool) : Work (Option Paint) :=
  let p := program X
  let s := p.val
  let w := s.run (blocks s.width s.draws bs)
  ⟨w.val,p.cost + (readCost s.draws s.width + w.cost)⟩

def failed (bs : List Bool) := (execute X bs).val.isNone

theorem execute_spec (bs : List Bool) :
    (execute X bs).val.map lookup = (algorithm X).run
      (blocks (program X).val.width (program X).val.draws bs) := by
  rw [← program_spec]
  rfl

theorem output_correct {bs : List Bool} {out : Paint}
    (h : (execute X bs).val = some out) :
    (out.map Prod.fst).Perm X.vertices ∧ out.length = X.n ∧
      Proper X.graph X.vertices X.r (lookup out) := by
  let xs := blocks (program X).val.width (program X).val.draws bs
  have e := execute_spec X bs
  rw [h,Option.map_some] at e
  exact ⟨program_keys X (xs := xs) h,program_size X (xs := xs) h,
    (algorithm_correct X).sound _ _ e.symm⟩

theorem reject_all (h : ¬X.yes) (bs : List Bool) : (execute X bs).val = none := by
  have e := execute_spec X bs
  rw [no_false_positive X h] at e
  exact Option.map_eq_none_iff.mp e

theorem failure_count :
    (coins (fairBits X)).countP (failed X) = (algorithm X).misses := by
  let P := (program X).val
  have h : failed X = (fun xs => ((algorithm X).run xs).isNone) ∘ blocks P.width P.draws := by
    funext bs
    change (execute X bs).val.isNone = ((algorithm X).run _).isNone
    rw [← execute_spec]
    simp
  rw [h,← List.countP_map]
  change ((coins (P.draws*P.width)).map (blocks P.width P.draws)).countP _ = _
  rw [blocks_uniform]
  have e : tapes P.width P.draws = (algorithm X).space := by rw [← program_spec]; rfl
  rw [e]
  rfl

theorem failure_bound (yes : X.yes) :
    128 * (coins (fairBits X)).countP (failed X) < 2^(fairBits X) := by
  have count := (algorithm_correct X).success yes
  rw [Experiment.length] at count
  have e : (algorithm X).bits = fairBits X := by rw [← program_spec]; rfl
  rw [failure_count,← e]
  rw [e] at count ⊢
  exact count

def graphCap (n : Nat) :=
  setupCap n + (32*(n*(8+3*(n+2))+n+1) + runCap n)

theorem execute_cost (bs : List Bool) :
    (execute X bs).cost ≤ graphCap X.n + coefficient X.k * 2^X.k := by
  let p := (program X).val
  have hk : X.k ≤ X.n := X.valid
  have b : fairBits X ≤ X.n * (8+3*(X.n+2)) :=
    Nat.le_trans (fairBits_bound X) (Nat.le_trans (bit_limit_poly X.k)
      (Nat.mul_le_mul hk (by omega)))
  have cost : readCost p.draws p.width ≤ 32*(X.n*(8+3*(X.n+2))+X.n+1) :=
    Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.add_le_add b (Nat.le_trans (draws_bound X) hk)))
  have e := program_run X (blocks_length p.width p.draws bs)
  refine Nat.le_trans (Nat.add_le_add (program_setup X) (Nat.add_le_add cost e)) ?_
  rw [graphCap,algebraCap]
  omega

theorem graph_bound (n : Nat) : graphCap n ≤ 30000*(n+1)^3 := by
  unfold graphCap setupCap scanFee greedyCap runCap finishCap graphPass putFee
  grind

def budget (n k : Nat) :=
  30000*(n+1)^3 + 10^13*(k+1)^7*(levels k)^3*2^k

theorem sharp_cost (bs : List Bool) : (execute X bs).cost ≤ budget X.n X.k :=
  Nat.le_trans (execute_cost X bs) (Nat.add_le_add (graph_bound X.n)
    (Nat.mul_le_mul_right _ (coefficient_bound X.k)))

/-- The statement is unconditional on the graph instance. Its witness,
running cost, and failure count all refer to the same executable function. -/
theorem constructive :
    (∀ bs out, (execute X bs).val = some out →
      (out.map Prod.fst).Perm X.vertices ∧ out.length = X.n ∧
      Proper X.graph X.vertices X.r (lookup out)) ∧
    (¬X.yes → ∀ bs, (execute X bs).val = none) ∧
    (X.yes → 128 * (coins (fairBits X)).countP (failed X) < 2^(fairBits X)) ∧
    (coins (fairBits X)).length = 2^(fairBits X) ∧
    fairBits X = (if randomCase X then X.t*width (X.t*edgeCount X) else 0) ∧
    fairBits X ≤ 2*(X.t-1)*width (X.t*(X.t-1)) ∧ fairBits X ≤ bitLimit X.k ∧
    ∀ bs, (execute X bs).cost ≤ budget X.n X.k :=
  ⟨fun _ _ h => output_correct X h,reject_all X,failure_bound X,coin_count _,
    fairBits_eq X,fairBits_comparison X,fairBits_bound X,sharp_cost X⟩

end DualColoring.Direct
