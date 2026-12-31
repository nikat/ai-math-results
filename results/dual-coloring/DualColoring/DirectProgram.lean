import DualColoring.DirectFastGraph

/-!
# Assembly of the metered coloring program

The peeling pass is shared by preparation and reconstruction. The final
output has exactly one pair per original vertex. A verifier checks every
reported color and every adjacency.
-/

namespace DualColoring.Direct.Fast
open Circuit Sieve
open Uniform (Work tick)

variable (X : Input)

abbrev cut := peel X.graph X.vertices X.r

theorem survivors : (cut X).val.1 = X.remaining := (peel_spec _ _ _).1

def beginWith (W : List Nat) (e : W = X.remaining) : Work (Schedule Blocks) :=
  prepare X.n X.r (X.graph.relabel W) W.length (W.length-X.r)
    (by rw [e]; exact X.degree)

theorem begin_eq : beginWith X (cut X).val.1 (survivors X) = prepared X := by
  suffices ∀ W (e : W = X.remaining), beginWith X W e = prepared X from this _ _
  intro W e
  subst W
  rfl

def finish (W : List Nat) (h : History) (p : Blocks) : Work (Option Paint) := do
  let b ← tick (graphPass X.n) (paint (relist W p))
  let out ← restore X.r b h
  tick (graphPass X.n) (if check X.graph X.vertices X.r (lookup out) then some out else none)

abbrev finalPass (p : Blocks) := finish X (cut X).val.1 (cut X).val.2 p

theorem finish_val (p : Blocks) :
    (finalPass X p).val.map lookup = checked X p := by
  unfold finalPass finish
  rw [survivors]
  simp only [Uniform.bind_val,Uniform.tick_val,cut,checked,color]
  split <;> simp_all [restore_val,lookup_paint]

theorem painted_length {p : Blocks} (hp : Goal X.reduced X.N X.t p) :
    (paint (relist (cut X).val.1 p)).length = X.N := by
  rw [paint_length,relist,← List.map_flatten,List.length_map,hp.1.1.length_eq,List.length_range]

def finishCap (n : Nat) := graphPass n + (4+n*putFee n n (2*n) + graphPass n)

theorem finish_cost {p : Blocks} (hp : Goal X.reduced X.N X.t p) :
    (finalPass X p).cost ≤ finishCap X.n := by
  have h : Fits (cut X).val.2 X.n := (peel_spec _ _ _).2.2.1
  have small := Nat.le_trans (Nat.le_of_eq (painted_length X hp)) X.order
  have c := restore_cost (show X.r ≤ X.n from Nat.sub_le _ _) _ small _ h
  simp only [finalPass,finish,Uniform.bind_cost,Uniform.tick_cost,Uniform.tick_val]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.le_trans c (Nat.add_le_add_left (Nat.mul_le_mul_right _ h.1) _)) _) _

theorem finish_size {p : Blocks} (hp : Goal X.reduced X.N X.t p) {out : Paint}
    (ok : (finalPass X p).val = some out) : out.length = X.n := by
  simp only [finalPass,finish,Uniform.bind_val,Uniform.tick_val] at ok
  split at ok
  · obtain rfl := Option.some.inj ok
    rw [restore_length,painted_length X hp]
    have len := (peel_spec X.graph X.vertices X.r).2.1
    rw [← show _ = X.N from congrArg List.length (survivors X)]
    exact len
  contradiction

def emit (S : Schedule Blocks) (W : List Nat) (h : History) : Schedule Paint :=
  ⟨S.width,S.draws,fun xs => do
    let a ← S.run xs
    match a with
    | some p => finish X W h p
    | none => tick 4 none⟩

def program : Work (Schedule Paint) :=
  let b := cut X
  let s := beginWith X b.val.1 (survivors X)
  ⟨emit X s.val b.val.1 b.val.2,b.cost+s.cost⟩

theorem program_val :
    (program X).val = emit X (prepared X).val (cut X).val.1 (cut X).val.2 := by
  simp only [program,begin_eq]

def Schedule.colors (S : Schedule Paint) : Experiment Colors :=
  ⟨S.width,S.draws,fun xs => (S.run xs).val.map lookup⟩

theorem program_spec : (program X).val.colors = algorithm X := by
  rw [program_val,algorithm,← prepared_spec]
  simp only [emit,Schedule.colors,Schedule.spec,transform,Uniform.bind_val]
  congr 1
  funext xs
  cases ((prepared X).val.run xs).val with
  | none => rfl
  | some p => exact finish_val X p

theorem prepared_sound {p : Blocks} {xs : List Nat}
    (ok : ((prepared X).val.run xs).val = some p) : Goal X.reduced X.N X.t p := by
  apply (residual_correct X).sound xs p
  rw [← prepared_spec]
  exact ok

theorem program_size {out : Paint} {xs : List Nat}
    (ok : ((program X).val.run xs).val = some out) : out.length = X.n := by
  rw [program_val,emit] at ok
  simp only [Uniform.bind_val] at ok
  cases e : ((prepared X).val.run xs).val with
  | none => rw [e] at ok; contradiction
  | some p => rw [e] at ok; exact finish_size X (prepared_sound X e) ok

def setupCap (n : Nat) := (n+1)*scanFee n + (3*graphPass n + greedyCap n)

theorem program_setup : (program X).cost ≤ setupCap X.n := by
  simp only [program,begin_eq]
  exact Nat.add_le_add (peel_spec X.graph X.vertices X.r).2.2.2 (prepared_setup X)

def runCap (n : Nat) := 4+graphPass n+(4+finishCap n)

theorem program_run {xs : List Nat} (len : xs.length = (program X).val.draws) :
    ((program X).val.run xs).cost ≤ runCap X.n + algebraCap X.k := by
  rw [program_val] at len ⊢
  have le := prepared_run X (xs := xs) len
  rw [emit,Uniform.bind_cost]
  unfold runCap
  cases e : ((prepared X).val.run xs).val with
  | none => simp only [Uniform.tick_cost]; omega
  | some p =>
    have c := finish_cost X (prepared_sound X e)
    exact Nat.le_trans (Nat.add_le_add le c) (by omega)

end DualColoring.Direct.Fast
