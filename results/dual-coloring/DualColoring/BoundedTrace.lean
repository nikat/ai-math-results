import DualColoring.BoundedController

/-!
# A first-order execution for every prefix

Each intermediate mode keeps the data and the dispatch state frozen.
Consequently every intermediate state needs just the bounded dispatch
registers, a mode tag and two more word registers.
-/
namespace DualColoring.Uniform.Bounded.VM.Scalar.Controller
open Expanded (overhead)
variable {w : Nat} {b : Bool}

private theorem run_add (n k : Word w) (i j : Nat) (s : Config w) :
    execute n k (i+j) s = execute n k j (execute n k i s) := by
  induction i generalizing s with
  | zero => rw [Nat.zero_add,execute]
  | succ i ih => rw [Nat.succ_add,execute,execute,ih]

private theorem scalar_succ (n k : Word w) (i : Nat) (s : Scalar.State w) :
    Scalar.execute n k (i+1) s = Scalar.next n k (Scalar.execute n k i s) := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih => exact ih _

theorem trace (n k : Word w) (j : Nat) (S : Memory w) (c : Code b)
    (x : Heap.Handle w) (hw : staticBound c < 2^w) :
    let s := State.enter S c x []
    ∃ i, j ≤ i ∧ i ≤ (w+1)*(j*overhead c) ∧
      execute n k i ⟨s,.ready⟩ = ⟨Scalar.execute n k j s,.ready⟩ ∧
      ∀ u, u < i → ∃ v, (execute n k u ⟨s,.ready⟩).core = Scalar.execute n k v s := by
  let s := State.enter S c x []
  induction j with
  | zero => exact ⟨0,Nat.le_refl _,Nat.zero_le _,rfl,fun _ h => False.elim (by omega)⟩
  | succ j ih =>
    obtain ⟨i,li,hi,ei,earlier⟩ := ih
    let t := Scalar.execute n k j s
    have sub : t.view.items ⊆ rom c := by
      unfold t
      rw [Scalar.execute_view]
      exact (control n k j S.view c x).2
    have deg := Expanded.degree_le t sub
    obtain ⟨r,pos,bound,eq,frozen⟩ := one_step n k t (Nat.lt_of_le_of_lt deg hw)
    have each : r ≤ (w+1)*overhead c := by
      unfold overhead
      rw [Nat.succ_mul w,Nat.mul_add,Nat.mul_succ w 5]
      omega
    refine ⟨i+r,by omega,?_,?_,?_⟩
    · rw [Nat.succ_mul j,Nat.mul_add]
      exact Nat.add_le_add hi each
    · rw [run_add,ei,scalar_succ]
      exact eq
    · intro u hu
      by_cases he : u < i
      · exact earlier u he
      obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt he)
      rw [run_add,ei]
      exact ⟨j,frozen a (by omega)⟩

theorem every_step (n k : Word w) (j : Nat) (S : Memory w) (c : Code true)
    (x : Heap.Handle w) (hw : staticBound c < 2^w) :
    ControlOK c (execute n k j ⟨.enter S c x [],.ready⟩).core := by
  obtain ⟨i,hi,_,_,prev⟩ := trace n k (j+1) S c x hw
  obtain ⟨v,hv⟩ := prev j hi
  rw [hv]
  unfold ControlOK
  rw [Scalar.execute_view,Scalar.State.view]
  exact ⟨(control n k v S.view c x).1,Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hw,
    (control_words n k v S.view c x hw).2⟩

theorem finish {n k : Word w} {j : Nat} {S T : Memory w} {c : Code b}
    {x y : Heap.Handle w} (hw : staticBound c < 2^w)
    (h : Scalar.drive n k j (.enter S c x []) = .ret T y []) :
    execute n k ((w+1)*(j*overhead c)) ⟨.enter S c x [],.ready⟩ =
      ⟨.ret T y [],.ready⟩ := by
  rw [Scalar.drive_eq] at h
  obtain ⟨i,_,hi,e,_⟩ := trace n k j S c x hw
  rw [h] at e
  obtain ⟨more,eq⟩ := Nat.exists_eq_add_of_le hi
  rw [eq,run_add,e]
  clear eq hi
  induction more with
  | zero => rfl
  | succ _ ih => exact ih

end DualColoring.Uniform.Bounded.VM.Scalar.Controller
