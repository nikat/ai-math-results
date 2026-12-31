import DualColoring.DirectFastBuild

/-!
# Ranked backward pass

An unsatisfactory low slice is removed by adding its entire value to
the current product. A second evaluation of the high slice is unnecessary.
-/

namespace DualColoring.Direct.Fast
open Lean.Grind Lean.Grind.Semiring Lean.Grind.CommSemiring
open Binary Square Projection Convolution Sieve Circuit
open Uniform (Work Ops tick walk)

variable (S : Supply) [Coding S] (K : Kernel) (T : Ops)

def select (v : Nat) (r : Plan S.param.ct K.t) (b : A S K.t) :
    List Nat → A S K.t → A S K.t → Work (Selection S.param.ct K)
  | [], _, z => tick (fee S K) ⟨[],z,0⟩
  | u::us, f, z => do
    let lo ← tick (fee S K) (part S.param.ct K.t ((Neigh K v).idxOf u) false f)
    let x ← replay S K T 0 r.saved lo
    let y ← product S K.t T b x
    if (model S.param.ct K.t).top y = 0 then
      let q ← select v r b us (f + lo) (z + y)
      tick (3*fee S K) ⟨u::q.picked,q.product,q.tests+1⟩
    else
      let q ← select v r b us lo y
      tick (3*fee S K) ⟨q.picked,q.product,q.tests+1⟩

def recover (B : Book S.param.ct K) : Nat → Live → A S K.t → Work Blocks
  | 0, _, _ => tick (fee S K) []
  | v+1, s, z => do
    if s v then
      let r ← tick (fee S K) (get S.param.ct K B v)
      let b ← product S K.t T z r.answer
      let q ← select S K T v r.plan b (Neigh K v) r.initial z
      let p ← recover B v (erase s q.picked) q.product
      tick (fee S K) ((v::q.picked)::p)
    else
      let p ← recover B v s z
      tick (fee S K) p

variable (a : Nat → S.carrier) (y : Edge → S.carrier)

def solve : Work (Option Blocks) := do
  let B ← forward S K T a y K.N
  if (model S.param.ct K.t).top B.product = 0 then tick (fee S K) none
  else
    let p ← recover S K T B K.N (fun _ => true) B.product
    tick (fee S K) (some p)

variable (ht : T = Uniform.ops S)

include ht in
theorem select_val (v : Nat) (r : Plan S.param.ct K.t) (b : A S K.t)
    (us : List Nat) (f z : A S K.t) :
    (select S K T v r b us f z).val =
    Direct.select S.param.ct K v (runMap S.param.ct K r) b us f z := by
  induction us generalizing f z with
  | nil => rfl
  | cons u us ih =>
    rw [select,Direct.select]
    simp only [Uniform.bind_val,Uniform.tick_val,lower,Direct.change,zero_mul,add_zero,
      product_val S K.t ht,replay_val S K T ht,runMap]
    split <;> simp [ih,runMap]

include ht in
theorem recover_val (B : Book S.param.ct K) (n : Nat) (s : Live) (z : A S K.t) :
    (recover S K T B n s z).val = Direct.recover S.param.ct K B n s z := by
  induction n generalizing s z with
  | zero => rfl
  | succ n ih =>
    rw [recover,Direct.recover]
    split <;> simp [product_val S K.t ht,select_val S K T ht,ih]

include ht in
theorem solve_val : (solve S K T a y).val = Direct.solve S.param.ct K a y := by
  simp only [solve,Direct.solve,Uniform.bind_val,forward_val S K T a y ht]
  split <;> simp [recover_val S K T ht]

theorem select_cost (v : Nat) (r : Plan S.param.ct K.t) (b : A S K.t)
    (us : List Nat) (f z : A S K.t) :
    (select S K T v r b us f z).cost ≤ (1+us.length*(4*r.saved.length+6))*fee S K := by
  induction us generalizing f z with
  | nil => simp [select]
  | cons u us ih =>
    rw [select,Uniform.bind_cost,Uniform.bind_cost,Uniform.bind_cost,Uniform.tick_cost,
      List.length_cons]
    split <;> rw [Uniform.bind_cost,Uniform.tick_cost] <;>
      refine Nat.le_trans (Nat.add_le_add (Nat.le_refl _)
        (Nat.add_le_add (replay_cost S K T _ _ _) (Nat.add_le_add (product_fee S K T _ _)
          (Nat.add_le_add (ih _ _) (Nat.le_refl _))))) ?_ <;> apply Nat.le_of_eq <;> grind

theorem recover_cost (B : Book S.param.ct K) (hb : Cached S.param.ct K a y K.N B)
    (n : Nat) (hn : n ≤ K.N) (s : Live) (z : A S K.t) :
    (recover S K T B n s z).cost ≤ (1+16*(K.t+1)*((edges K.G n).length+n))*fee S K := by
  induction n generalizing s z with
  | zero => simp [recover,edges,names]
  | succ n ih =>
    have hv : n < K.N := hn
    rw [recover,edge_increment]
    split
    · let r := get S.param.ct K B n
      have sel (b : A S K.t) : (select S K T n r.plan b (Neigh K n) r.initial z).cost ≤
          (1+(Neigh K n).length*(4*K.t+6))*fee S K := by
        refine Nat.le_trans (select_cost S K T _ _ _ _ _ _) (Nat.mul_le_mul_right _
          (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _))
        rw [show r.plan.saved.length = _ from (hb.good n hv hv).size]
        have := neigh_lt K hv
        omega
      simp only [Uniform.bind_cost,Uniform.tick_cost,Uniform.tick_val]
      refine Nat.le_trans (Nat.add_le_add (Nat.le_refl _) (Nat.add_le_add (product_fee S K T _ _)
        (Nat.add_le_add (sel _) (Nat.add_le_add (ih (by omega) _ _) (Nat.le_refl _))))) ?_
      grind
    · rw [Uniform.bind_cost,Uniform.tick_cost]
      refine Nat.le_trans (Nat.add_le_add (ih (by omega) _ _) (Nat.le_refl _)) ?_
      grind

include ht in
theorem solve_cost (ha : Labels K a) :
    (solve S K T a y).cost ≤ 64*(K.t+1)*(M K+K.N+1)*fee S K := by
  let B := forward S K T a y K.N
  have hb : Cached S.param.ct K a y K.N B.val := by
    rw [show B.val = _ from forward_val S K T a y ht K.N]
    exact forward_correct _ _ _ _ ha _ (Nat.le_refl _)
  rw [solve,Uniform.bind_cost]
  unfold M
  split
  · rw [Uniform.tick_cost]
    refine Nat.le_trans (Nat.add_le_add (forward_cost S K T a y _ (Nat.le_refl _)) (Nat.le_refl _)) ?_
    grind
  · rw [Uniform.bind_cost,Uniform.tick_cost]
    refine Nat.le_trans (Nat.add_le_add (forward_cost S K T a y _ (Nat.le_refl _))
      (Nat.add_le_add (recover_cost S K T a y _ hb _ (Nat.le_refl _) _ _) (Nat.le_refl _))) ?_
    grind

end DualColoring.Direct.Fast
