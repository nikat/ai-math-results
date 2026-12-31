import MSSC.PackRoundScratchFold

/-! A minimum over a finite interval. Keep just the best index.
Rereading its score lets the current trial use the same scratch
space. All scores are signed integers and ties keep the first index. -/
namespace MSSC.Edition2.Scratch
open RAM RAM.Flow

def winner (f : Nat → Int) : Nat → Nat
  | 0 => 0
  | i+1 => let a := winner f i
           if f i < f a then i else a

theorem winner_le (f : Nat → Int) (n : Nat) : winner f n ≤ n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ i ih =>
    simp only [winner]
    split <;> omega

theorem winner_lt (f : Nat → Int) {n : Nat} (p : 0 < n) : winner f n < n := by
  cases n with
  | zero => contradiction
  | succ i =>
    have := winner_le f i
    simp only [winner]
    split <;> omega

theorem winner_min (f : Nat → Int) {i n : Nat} (lt : i < n) :
    f (winner f n) ≤ f i := by
  induction n with
  | zero => contradiction
  | succ j ih =>
    by_cases h : i = j
    · subst i
      simp only [winner]
      split <;> omega
    have := ih (by omega)
    rw [winner]
    dsimp only
    split <;> omega

variable {I : Type} {S : Scope I} {k H T : I → Nat} {f : I → Nat → Int}

private theorem compare (addr : Reads S S.h) (cnt : Reads S k)
    (job : Scratch (S.pick k) (fun a => H a.1) (fun a => f a.1 a.2.val) (fun a => T a.1)) :
    let d := fun i j => (↑(winner (f i) j) : Int)
    Scratch (S.fold k d) (fun a => H a.1) (fun a => d a.1 (a.2.val+1))
      (fun a => T a.1 + T a.1) := by
  let d := fun i j => (↑(winner (f i) j) : Int)
  let D := S.fold k d
  let chosen := fun a : Cursor k =>
    (⟨a.1, ⟨winner (f a.1) a.2.val,Nat.lt_of_le_of_lt (winner_le ..) a.2.isLt⟩⟩ : Cursor k)
  have prev : View (S.pick k) D chosen :=
    ⟨fun x => match x with
      | none => none
      | some b => some (some b), by intro a x; cases x <;> rfl,
     fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  have now : View (S.pick k) D id := View.bind _ _
  let old := fun a : Cursor k => f a.1 (chosen a).2.val
  let new := fun a : Cursor k => f a.1 a.2.val
  have ptr : Reads D D.h := addr.view (View.fold S k d)
  have a : Scratch D (fun a => H a.1) old (fun a => T a.1) := job.view prev
  have b : Scratch (D.bind old) (fun a => H a.1) new (fun a => T a.1) :=
    job.view (now.trans (View.bind _ old))
  have u := (Read.bound_arg D a.small).bind new
  have v := Read.bound_arg (D.bind old) b.small
  have w := Read.bind (Read.bind (cnt.index.view now) old) new
  have z := Read.bind (Read.bind (cnt.index.view prev) old) new
  apply a.next ptr
  apply b.use (ptr.bind old)
  apply ((u.sub v).ifPos w z).congr
  intro i
  dsimp only [old,new,chosen,d,id]
  rw [winner]
  dsimp only
  split <;> split <;> omega

theorem best (addr : Reads S S.h) (cnt : Reads S k) (room : ∀ i, S.h i < H i)
    (job : Scratch (S.pick k) (fun a => H a.1) (fun a => f a.1 a.2.val) (fun a => T a.1)) :
    Scratch S H (fun i => ↑(winner (f i) (k i))) (fun i => (T i+T i+1)*k i) := by
  let d := fun i j => (↑(winner (f i) j) : Int)
  have init : Read S (fun i => d i 0) := Read.literal S 0
  apply (fold (d:=d) (T:=fun a => T a.1+T a.1) addr cnt room init
    (compare addr cnt job)).mono
  intro i
  have eq := fee_eq (fun _ => T i+T i) 0 (k i)
  rw [charges_fixed] at eq
  exact Nat.le_of_eq eq.symm

end MSSC.Edition2.Scratch
