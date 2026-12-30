import DualColoring.DirectFast

/-!
# Metered direct substitution

Scalar arrays are manipulated by the ranked implementation in DirectFast.
One pass pays for all mask positions, with a polynomial allowance per
position. Passing a table or a saved plan passes a handle.
-/

namespace DualColoring.Direct.Fast
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Binary Square Projection Convolution
open Uniform (Work Ops tick walk)

variable (S : Supply) [Coding S] (K : Kernel) (T : Ops)

def passRate (b n t m : Nat) :=
  productRate b t + 512*((n+1)^2+(m+1)*(t+1)+1)

def fee := passRate S.bits K.N K.t (M K)*2^K.t

omit [Coding S] in
theorem fee_pos : 1 ≤ fee S K := by
  apply Nat.mul_pos _ (Nat.pow_pos (by decide))
  unfold passRate
  omega

theorem product_fee (x y : A S K.t) :
    (product S K.t T x y).cost ≤ fee S K := by
  exact Nat.le_trans (product_cost _ _ _ _ _) (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))

def change (i : Nat) (w x : A S K.t) : Work (A S K.t) := do
  let z ← product S K.t T w (part S.param.ct K.t i true x)
  tick (3 * fee S K) (part S.param.ct K.t i false x + z)

def inverse (i : Nat) (w : A S K.t) : Work (A S K.t) := do
  let z ← product S K.t T (variableAt S.param.ct K.t i + part S.param.ct K.t i false w)
    (part S.param.ct K.t i true w)
  let y ← product S K.t T z (scaleInv S.param.ct K.t i w)
  tick (5 * fee S K) y

def compile (i : Nat) : List (A S K.t) → Work (Plan S.param.ct K.t)
  | [] => tick (fee S K) ⟨[],0⟩
  | w::ws =>
    let u := inverse S K T i w
    let next := walk ws (change S K T i u.val)
    let tail := compile (i+1) next.val
    ⟨⟨w :: tail.val.saved, ws.length + tail.val.updates⟩,
      u.cost + (next.cost + (tail.cost + fee S K))⟩
termination_by ws => ws.length
decreasing_by simp

def replay (i : Nat) : List (A S K.t) → A S K.t → Work (A S K.t)
  | [], x => tick (fee S K) x
  | w::ws,x => do
    let y ← replay (i+1) ws x
    change S K T i w y

theorem change_cost (i : Nat) (w x : A S K.t) : (change S K T i w x).cost ≤ 4*fee S K := by
  have h := product_fee S K T w (part S.param.ct K.t i true x)
  simp only [change,Uniform.bind_cost,Uniform.tick_cost]
  omega

theorem inverse_cost (i : Nat) (w : A S K.t) : (inverse S K T i w).cost ≤ 7*fee S K := by
  let x := variableAt S.param.ct K.t i + part S.param.ct K.t i false w
  let y := part S.param.ct K.t i true w
  have h := product_fee S K T x y
  have a := product_fee S K T (product S K.t T x y).val (scaleInv S.param.ct K.t i w)
  simp only [inverse,Uniform.bind_cost,Uniform.tick_cost]
  unfold x y at h a
  omega

theorem compile_cost (i : Nat) (ws : List (A S K.t)) :
    (compile S K T i ws).cost ≤ 8 * (ws.length+1)^2 * fee S K := by
  match ws with
  | [] =>
    rw [compile]
    simp only [Uniform.tick_cost,List.length_nil]
    omega
  | w :: ws =>
    let u := inverse S K T i w
    let k := walk ws (change S K T i u.val)
    have price : u.cost ≤ 7*fee S K := inverse_cost S K T _ _
    have step : k.cost ≤ ws.length * (8 * fee S K) := by
      apply Nat.le_trans (Uniform.walk_bound ws _ (c := 4*fee S K)
        (fun _ _ => change_cost S K T _ _ _))
      exact Nat.mul_le_mul_left _ (by have := fee_pos S K; omega)
    have tail := compile_cost (i+1) k.val
    have len : k.val.length = ws.length := by simp [k]
    rw [len] at tail
    rw [compile]
    simp only [List.length_cons]
    refine Nat.le_trans (Nat.add_le_add price (Nat.add_le_add step
      (Nat.add_le_add tail (Nat.le_refl _)))) ?_
    grind
termination_by ws.length
decreasing_by simp

theorem replay_cost (i : Nat) (ws : List (A S K.t)) (x : A S K.t) :
    (replay S K T i ws x).cost ≤ (4*ws.length+1)*fee S K := by
  induction ws generalizing i with
  | nil => simp [replay]
  | cons w ws ih =>
    rw [replay, Uniform.bind_cost]
    refine Nat.le_trans (Nat.add_le_add (ih (i+1)) (change_cost S K T _ _ _)) ?_
    rw [List.length_cons]
    grind

variable (ht : T = Uniform.ops S)
include ht

theorem change_val (i : Nat) (w x : A S K.t) :
    (change S K T i w x).val = Direct.change S.param.ct K.t i w x := by
  simp [change,product_val S _ ht,Direct.change]

theorem inverse_val (i : Nat) (w : A S K.t) :
    (inverse S K T i w).val = Direct.inverse S.param.ct K.t i w := by
  simp [inverse,product_val S _ ht,Direct.inverse]

theorem compile_val (i : Nat) (ws : List (A S K.t)) :
    (compile S K T i ws).val = Direct.compile S.param.ct K.t i ws := by
  match ws with
  | [] => simp [compile,Direct.compile]
  | w::ws =>
    let next := ws.map (Direct.change S.param.ct K.t i (Direct.inverse S.param.ct K.t i w))
    have tail := compile_val (i+1) next
    rw [compile,Direct.compile]
    simp only [Uniform.walk_val,change_val S K T ht,
      inverse_val S K T ht]
    rw [tail]
termination_by ws.length
decreasing_by simp

theorem replay_val (i : Nat) (ws : List (A S K.t)) (x : A S K.t) :
    (replay S K T i ws x).val = Direct.replay S.param.ct K.t i ws x := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih => simp only [replay,Uniform.bind_val,change_val S K T ht,ih,
      Direct.replay,Function.comp_apply]

end DualColoring.Direct.Fast
