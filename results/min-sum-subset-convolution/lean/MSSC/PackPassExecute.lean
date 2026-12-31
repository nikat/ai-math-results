import MSSC.PackPassStage

/-! Run every stage with one fixed command and a single reusable
workspace. The number of stages is logarithmic in the cell count.
The only extra exponential factor comes from candidate selection. -/
namespace MSSC.Edition2.Dense.Pass
open Block Contraction

private theorem flat (n t : Nat) : fee n (fun _ => t) = n*(t+1) := by
  unfold fee
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.sum_cons,Nat.succ_mul,Nat.add_comm]
    exact congrArg (· + (t+1)) ih

private theorem price {C T P Q : Nat} (k : Nat) (c : C ≤ T) (p : T ≤ 3*P) (q : 0 < Q) :
    C + fee k (fun _ =>
      (T+T+1)*Q + (C+T) + (C+T) + (C+T) + C + T + C) ≤
      (k*40+3)*((P+1)*Q+1) := by
  rw [flat]
  have small := Nat.le_mul_of_pos_right P q
  have m := Nat.mul_le_mul_right Q p
  rw [Nat.mul_assoc] at m
  have one : (T+T+1)*Q + (C+T) + (C+T) + (C+T) + C + T + C + 1 ≤
      40*((P+1)*Q+1) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul P,Nat.one_mul]
    omega
  have old : C ≤ 3*((P+1)*Q+1) := by rw [Nat.add_mul P,Nat.one_mul];omega
  rw [Nat.add_mul (k*40) 3,Nat.mul_assoc k]
  exact Nat.le_trans (Nat.add_le_add old (Nat.mul_le_mul_left k one))
    (Nat.le_of_eq (Nat.add_comm ..))

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Pass p} {T R P dest : I → Nat}

theorem Input.iterate (h : Input S w T R) (l : Leg)
    (room : ∀ i, S.h i + need (R i) (Pass.cells w i) ≤ dest i) :
    Increment S dest (fun i => 2^(w i).v.n)
      (fun i => Pass.cells w i + fee (w i).stages (fun _ => stageCost w T i))
      (fun i => (w i).result l) := by
  let k := fun i => (w i).stages
  let ctx := View.pick S k
  let old := fun j : Cursor k => (w j.1).live j.2.val
  have next := h.grow ctx.extendsTo
  have low (i : I) : S.h i + Pass.cells w i ≤ dest i := by
    have x := room i
    unfold need at x
    omega
  refine Stages.loop (C:=Pass.cells w) (k:=k) (L:=fun i => 2^(w i).v.n) h.cells h.stages low
    (fun i => (w i).live) (fun _ _ => rfl)
    (fun j => (w j.1).term (old j) l) (fun j => stageCost w T j.1)
    (next.term_width old l) ?_
  have eq : (fun j : Cursor k => (w j.1).live (j.2.val+1)) =
      (fun j : Cursor k => (w j.1).rest (old j)) := funext fun _ => Pass.live.eq_2 ..
  rw [eq]
  intro J D q e
  exact next.step (dest:=fun i : Cursor k => dest i.1) old l (fun i => room i.1) e

theorem Input.execute (h : Input S w T R) (l : Leg) (rate : ∀ i, T i ≤ 3*P i)
    (room : ∀ i, S.h i + need (R i) (Pass.cells w i) ≤ dest i) :
    Increment S dest (fun i => 2^(w i).v.n)
      (fun i => (P i+1)*2^(2*Rounds.h (w i).v.n)) (fun i => (w i).result l) := by
  have act := h.iterate l room
  exact act.reprice ((h.polynomial.mul (Poly.const _ 40)).add (Poly.const _ 3))
    (fun i => price (Q:=2^(2*Rounds.h (w i).v.n)) (w i).stages (h.enough i) (rate i) (Nat.two_pow_pos _))

end MSSC.Edition2.Dense.Pass
