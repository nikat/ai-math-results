import MSSC.PackRoundScratchFold

/-! Reuse a single working interval for two scores or a
polynomial number of updates. Both results of a pair reach the
last expression in registers. The array has no extra reserved cell. -/
namespace MSSC.Edition2.Scratch
variable {I : Type} {S : Scope I} {k H T : I → Nat} {u v w : I → Int}
    {d : I → Nat → Int}

theorem combine (a : Scratch S H u T) (b : Scratch S H v T)
    (addr : Reads S S.h) (z : Read ((S.bind u).bind v) w) : Scratch S H w T := by
  have right : Scratch (S.bind u) H v T := b.view (View.bind _ u)
  exact (a.next addr (right.use (addr.bind _) z)).reprice (.const _ 2)
    fun _ => by omega

theorem fold_fixed (count : Reads S k) (addr : Reads S S.h) (room : ∀ i, S.h i < H i)
    (initial : Read S (fun i => d i 0))
    (step : Scratch (S.fold k d) (fun a => H a.1) (fun a => d a.1 (a.2.val+1))
      (fun a => T a.1)) :
    Scratch S H (fun i => d i (k i)) (fun i => (T i+1)*k i) := by
  apply (fold (T:=fun a => T a.1) addr count room initial step).mono
  intro i
  have eq := fee_eq (fun _ => T i) 0 (k i)
  rw [charges_fixed] at eq
  exact Nat.le_of_eq eq.symm

theorem small_fold (count : Reads S k) (small : Poly S.n k)
    (addr : Reads S S.h) (room : ∀ i, S.h i < H i)
    (initial : Read S (fun i => d i 0))
    (step : Scratch (S.fold k d) (fun a => H a.1) (fun a => d a.1 (a.2.val+1))
      (fun a => T a.1)) :
    Scratch S H (fun i => d i (k i)) T :=
  (fold_fixed (T:=T) count addr room initial step).reprice small fun _ =>
    Nat.le_of_eq (Nat.mul_comm ..)

end MSSC.Edition2.Scratch
