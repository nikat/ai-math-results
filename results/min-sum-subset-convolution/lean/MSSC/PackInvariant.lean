import MSSC.PackScratchNext

/-! Loop bodies can return any memory satisfying the next invariant.
The same fixed body must work at every iteration, including when
temporary memory left by the preceding iteration is arbitrary. -/
namespace MSSC.Edition2
open RAM RAM.Flow

variable {I : Type} {k : I → Nat} {P : I → Nat → Mem → Prop} {S : Scope I}

def fee (n : Nat) (f : Fin n → Nat) := (List.ofFn (fun i => f i+1)).sum

theorem fee_eq (f : Nat → Nat) (i n : Nat) :
    charges f i n = fee n (fun j => f (i+j.val)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [charges,ih,fee,fee,List.ofFn_succ,List.sum_cons]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    rw [show (fun x : Fin n => f (i+1+x.val)+1) =
      (fun x : Fin n => f (i+(x.val+1))+1) by funext x;rw [show i+1+x.val=i+(x.val+1) by omega]]

@[ext] structure Moment (k : I → Nat) (P : I → Nat → Mem → Prop) where
  point : Cursor k
  cell : Mem
  safe : P point.1 point.2.val cell

def Scope.moment (S : Scope I) (k : I → Nat) (P : I → Nat → Mem → Prop) :
    Scope (Moment k P) :=
  ((S.pick k).pre Moment.point).update Moment.cell

namespace Moment

variable (S : Scope I) (start : ∀ i, P i 0 (S.data i))
    (out : Moment k P → Mem) (step : ∀ x, P x.point.1 (x.point.2.val+1) (out x))

def trace (i : I) : ∀ j, j ≤ k i → {m : Mem // P i j m}
  | 0,_ => ⟨S.data i,start i⟩
  | j+1,h =>
    let old := trace i j (Nat.le_of_succ_le h)
    let x : Moment k P := ⟨⟨i,j,h⟩,old.val,old.property⟩
    ⟨out x,step x⟩

def data (i : I) (j : Nat) : Mem :=
  if h : j ≤ k i then (trace S start out step i j h).val else S.data i

theorem safe_at (i : I) (j : Nat) (h : j ≤ k i) : P i j (data S start out step i j) := by
  rw [data,dite_eq_left h]
  exact (trace _ _ _ _ _ _ _).property

def visit (x : Cursor k) : Moment k P :=
  ⟨x,data S start out step x.1 x.2.val,safe_at S start out step _ _ (Nat.le_of_lt x.2.isLt)⟩

theorem next (x : Cursor k) :
    data S start out step x.1 (x.2.val+1) = out (visit S start out step x) := by
  rw [data,dite_eq_left (show x.2.val+1 ≤ k x.1 from x.2.isLt),trace]
  change out _ = out _
  apply congrArg out
  apply Moment.ext
  · rfl
  dsimp only [visit,data]
  rw [dite_eq_left (Nat.le_of_lt x.2.isLt)]

end Moment

theorem Write.invariant {T : Cursor k → Nat} (count : Reads S k)
    (start : ∀ i, P i 0 (S.data i)) {out : Moment k P → Mem}
    (w : Write (S.moment k P) out (fun x => T x.point))
    (step : ∀ x, P x.point.1 (x.point.2.val+1) (out x)) :
    ∃ result, Write S result (fun i => fee (k i) (fun j => T ⟨i,j⟩)) ∧
      ∀ i, P i (k i) (result i) := by
  let d := Moment.data S start out step
  let f := Moment.visit S start out step
  let C := fun i j => if h : j < k i then T ⟨i,j,h⟩ else 0
  have ctx : View (S.moment k P) (S.within k d) f :=
    ⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have initial (i : I) : d i 0 = S.data i := by
    simp [d,Moment.data,Moment.trace]
  have body : Write (S.within k d) (fun x => d x.1 (x.2.val+1)) (fun x => C x.1 x.2.val) :=
    ((w.view ctx).congr (fun x => (Moment.next S start out step x).symm)).mono
      (fun x => by rw [show C x.1 x.2.val = T x from dite_eq_left x.2.isLt];exact Nat.le_refl _)
  refine ⟨_,(Write.traverse (C:=C) count initial body).mono ?_,
    fun i => Moment.safe_at S start out step _ _ (Nat.le_refl _)⟩
  intro i
  rw [fee_eq]
  exact Nat.le_of_eq (congrArg (fee (k i)) (funext fun j => by simp [C]))

end MSSC.Edition2
