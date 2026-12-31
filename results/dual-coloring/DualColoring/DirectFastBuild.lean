import DualColoring.DirectCells

/-!
# Metering the forward pass

Horner evaluation uses the ranked multiplier even for scalar factors.
The clique mask routine and cache layout are shared with the specification.
No leaf recursively calls the root evaluator.
-/
namespace DualColoring.Direct.Fast
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Binary Square Projection Convolution Sieve
open Uniform (Work Ops tick walk)

variable (S : Supply) [Coding S] (K : Kernel) (T : Ops)
    (a : Nat → S.carrier) (y : Edge → S.carrier)

def horner (x : A S K.t) : List (A S K.t) → Work (A S K.t)
  | [] => tick (fee S K) 0
  | e::es => do
    let tail ← horner x es
    let z ← product S K.t T x tail
    tick (fee S K) (e+z)

def target (h : Nat → A S K.t) (u : Nat) : Work (A S K.t) := do
  let x ← horner S K T ((model S.param.ct K.t).emb (a u)) (model S.param.ct K.t).e
  product S K.t T x (h u)

def build (B : Book S.param.ct K) (v : Nat) (_hv : v < K.N) :
    Work (Record S.param.ct K) := do
  let f ← table S K y v
  let us ← tick (fee S K) (Neigh K v)
  let ws ← walk us (target S K T a (fun i => (get S.param.ct K B i).answer))
  let r ← compile S K T 0 ws
  let z ← replay S K T 0 r.saved f
  tick (fee S K) ⟨f,r,z⟩

def forward : Nat → Work (Book S.param.ct K)
  | 0 => tick (fee S K) ⟨[],1⟩
  | v+1 => do
    let B ← forward v
    if hv : v < K.N then
      let r ← build S K T a y B v hv
      let z ← product S K.t T r.answer B.product
      tick (fee S K) ⟨B.entries ++ [r],z⟩
    else tick (fee S K) B

variable (ht : T = Uniform.ops S)

include ht in
theorem horner_val (x : A S K.t) (es : List (A S K.t)) :
    (horner S K T x es).val = form es x := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [horner,form,product_val S K.t ht,ih]

include ht in
theorem target_val (h : Nat → A S K.t) (u : Nat) :
    (target S K T a h u).val = Target S.param.ct K.t (a u) (h u) := by
  simp [target,horner_val S K T ht, product_val S K.t ht,Target,L]

include ht in
theorem build_val (B : Book S.param.ct K) (v : Nat) (hv : v < K.N) :
    (build S K T a y B v hv).val = Direct.build S.param.ct K a y B v hv := by
  simp [build,Direct.build,table_val S K y hv,prepare,runMap,target_val S K T a ht,compile_val S K T ht,
    replay_val S K T ht]

include ht in
theorem forward_val (n : Nat) :
    (forward S K T a y n).val = Direct.forward S.param.ct K a y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [forward, Direct.forward]
    simp only [Uniform.bind_val,ih]
    split <;> simp [build_val S K T a y ht,product_val S K.t ht]

theorem horner_cost (x : A S K.t) (es : List (A S K.t)) :
    (horner S K T x es).cost ≤ (2*es.length+1)*fee S K := by
  induction es with
  | nil => simp [horner]
  | cons e es ih =>
    simp only [horner,Uniform.bind_cost,Uniform.tick_cost,List.length_cons]
    refine Nat.le_trans (Nat.add_le_add ih (Nat.add_le_add (product_fee S K T _ _)
      (Nat.le_refl _))) ?_
    grind

theorem target_cost (h : Nat → A S K.t) (u : Nat) :
    (target S K T a h u).cost ≤ (2*K.t+2)*fee S K := by
  rw [target,Uniform.bind_cost]
  refine Nat.le_trans (Nat.add_le_add (horner_cost S K T _ _) (product_fee S K T _ _)) ?_
  rw [(tower S.param.ct K.t).rank]
  grind

theorem compile_len (i : Nat) (ws : List (A S K.t)) :
    (compile S K T i ws).val.saved.length = ws.length := by
  match ws with
  | [] => simp [compile]
  | w::ws =>
    have ih := compile_len (i+1) (walk ws (change S K T i (inverse S K T i w).val)).val
    rw [compile]
    simp only [List.length_cons,ih]
    simp
termination_by ws.length
decreasing_by simp

theorem build_cost (B : Book S.param.ct K) (v : Nat) (hv : v < K.N) :
    (build S K T a y B v hv).cost ≤ 32*(K.t+1)*((Neigh K v).length+1)*fee S K := by
  let us := Neigh K v
  let f := target S K T a (fun i => (get S.param.ct K B i).answer)
  let ws := walk us f
  let r := compile S K T 0 ws.val
  let data := (table S K y v).val
  have m : us.length ≤ K.t := Nat.le_of_lt (neigh_lt K hv)
  have len : ws.val.length = us.length := by simp [ws]
  have size : r.val.saved.length = us.length := by
    rw [show r.val.saved.length = _ from compile_len S K T 0 ws.val,len]
  have w : ws.cost ≤ us.length*((2*K.t+6)*fee S K) := by
    apply Nat.le_trans (Uniform.walk_bound us f (c := (2*K.t+2)*fee S K)
      (fun _ _ => target_cost S K T a _ _))
    apply Nat.mul_le_mul_left
    have := fee_pos S K
    rw [Nat.add_mul,Nat.add_mul (2*K.t)]
    omega
  have c : r.cost ≤ 8*((us.length+1)*(K.t+1))*fee S K := by
    refine Nat.le_trans (compile_cost S K T 0 ws.val) (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ ?_))
    rw [len,Nat.pow_two]
    exact Nat.mul_le_mul_left _ (Nat.succ_le_succ m)
  have z : (replay S K T 0 r.val.saved data).cost ≤ (4*us.length+1)*fee S K :=
    Nat.le_trans (replay_cost S K T _ _ _) (Nat.mul_le_mul_right _ (by omega))
  simp only [build,Uniform.bind_cost,Uniform.tick_cost,Uniform.tick_val]
  refine Nat.le_trans (Nat.add_le_add (table_cost S K y hv) (Nat.add_le_add (Nat.le_refl _)
    (Nat.add_le_add w (Nat.add_le_add c (Nat.add_le_add z (Nat.le_refl _)))))) ?_
  grind

theorem edge_increment (n : Nat) :
    (edges K.G (n+1)).length = (edges K.G n).length + (Neigh K n).length := by
  unfold edges names
  rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,List.filter_append,
    List.length_append,List.filter_map,List.length_map]
  rfl

theorem forward_cost (n : Nat) (hn : n ≤ K.N) :
    (forward S K T a y n).cost ≤
      (1 + 36*(K.t+1)*((edges K.G n).length+n))*fee S K := by
  induction n with
  | zero => simp [forward,edges,names]
  | succ n ih =>
    have h : n < K.N := hn
    rw [forward,Uniform.bind_cost,dite_eq_left h,Uniform.bind_cost,Uniform.bind_cost,
      Uniform.tick_cost,edge_increment]
    refine Nat.le_trans (Nat.add_le_add (ih (Nat.le_of_lt h))
      (Nat.add_le_add (build_cost S K T a y _ n h)
        (Nat.add_le_add (product_fee S K T _ _) (Nat.le_refl _)))) ?_
    grind

end DualColoring.Direct.Fast
