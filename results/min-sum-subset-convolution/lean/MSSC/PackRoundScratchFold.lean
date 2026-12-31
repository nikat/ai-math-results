import MSSC.PackInvariant

/-! Iterate a scalar operation with temporary memory. Save the old
accumulator in a register before reusing the entire temporary interval.
The next iteration needs no condition on any other temporary cell. -/
namespace MSSC.Edition2.Scratch
open RAM RAM.Flow
variable {I : Type} {S : Scope I} {k H : I → Nat} {d : I → Nat → Int} {T : Cursor k → Nat}

private theorem width
    (initial : Read S (fun i => d i 0))
    (step : Scratch (S.fold k d) (fun a => H a.1) (fun a => d a.1 (a.2.val+1)) T) :
    ∃ r : Nat, ∀ i j, j ≤ k i → word (d i j) ≤ (S.n i+2)^r := by
  obtain ⟨a,A⟩ := initial.short
  obtain ⟨b,B⟩ := step.small
  refine ⟨max a b,?_⟩
  intro i j le
  cases j with
  | zero =>
    exact Nat.le_trans (A i) (Nat.pow_le_pow_right (show 0 < S.n i+2 by omega) (Nat.le_max_left _ _))
  | succ j =>
    exact Nat.le_trans (B ⟨i,j,le⟩) (Nat.pow_le_pow_right (show 0 < S.n i+2 by omega) (Nat.le_max_right _ _))

private theorem iterate (addr : Reads S S.h) (count : Reads S k) (room : ∀ i, S.h i < H i)
    (initial : Read S (fun i => d i 0))
    (step : Scratch (S.fold k d) (fun a => H a.1) (fun a => d a.1 (a.2.val+1)) T) :
    ∃ out, Write (S.grow H) out (fun i => fee (k i) (fun j => T ⟨i,j⟩)) ∧
      (∀ i j, j < S.h i ∨ H i ≤ j → out i j = S.data i j) ∧
      ∀ i, out i (S.h i) = d i (k i) := by
  let P := fun i j (m : Mem) => m (S.h i) = d i j ∧
    ∀ a, a < S.h i ∨ H i ≤ a → m a = S.data i a
  let m := fun i => write (S.data i) (S.h i) (d i 0)
  let D := (S.grow H).update m
  have start : ∀ i, P i 0 (m i) :=
    fun i => ⟨write_same ..,fun j p => write_other (show j ≠ S.h i by have := room i;omega) _ _⟩
  have src := Extends.self (S:=S) (n:=H) (fun i => Nat.le_of_lt (room i))
  have first : Write (S.grow H) m (fun _ => 0) :=
    (addr.grow src).store room (initial.grow src)
  have ext : Extends S D id := ⟨id,fun _ _ => rfl,fun _ => rfl,src.high,
    fun i j p => (start i).2 j (.inl p)⟩
  let E := D.moment k P
  let idx := fun x : Moment k P => x.point.1
  let acc := fun x : Moment k P => d x.point.1 x.point.2.val
  have low : Borrow (S.pick k) (S.moment k P) Moment.point :=
    ⟨⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => Nat.le_refl _,
      fun x j p => x.safe.2 j (.inl p)⟩,fun _ => rfl⟩
  have base : Extends S E idx :=
    ⟨some,fun _ _ => rfl,fun _ => rfl,fun x => Nat.le_of_lt (room (idx x)),
      fun x j p => x.safe.2 j (.inl p)⟩
  obtain ⟨r,sm⟩ := width initial step
  have val : Read E acc := by
    have bound : Short E.n (fun x => E.data x (S.h (idx x))) := by
      refine ⟨r,?_⟩
      intro x
      change word (x.cell (S.h x.point.1)) ≤ _
      rw [x.safe.1]
      exact sm _ _ (Nat.le_of_lt x.point.2.isLt)
    exact ((addr.grow base).load (fun x => room (idx x)) bound).congr fun x => x.safe.1
  obtain ⟨y,act,fr,out⟩ := step.run (low.bind (fun i => d i.1 i.2.val))
  have run : Write E y (fun x => T x.point) :=
    (val.scan.continueWith act).mono fun _ => Nat.le_of_eq (Nat.zero_add _)
  have safe (x : Moment k P) : P x.point.1 (x.point.2.val+1) (y x) :=
    ⟨out x,fun a ha => (fr x a ha).trans (x.safe.2 a ha)⟩
  obtain ⟨z,loop,inv⟩ := Write.invariant (S:=D) (P:=P) (T:=T) (count.grow ext) start run safe
  exact ⟨z,(first.seq loop).mono (fun _ => Nat.le_of_eq (Nat.zero_add _)),
    fun i => (inv i).2,fun i => (inv i).1⟩

theorem fold (addr : Reads S S.h) (count : Reads S k) (room : ∀ i, S.h i < H i)
    (initial : Read S (fun i => d i 0))
    (step : Scratch (S.fold k d) (fun a => H a.1) (fun a => d a.1 (a.2.val+1)) T) :
    Scratch S H (fun i => d i (k i)) (fun i => fee (k i) (fun j => T ⟨i,j⟩)) := by
  obtain ⟨r,p⟩ := width initial step
  refine ⟨⟨r,fun i => p i _ (Nat.le_refl _)⟩,room,?_⟩
  intro J D q ctx
  have ptr : Reads D D.h := (addr.grow ctx.toExtends).congr fun i => (ctx.same i).symm
  exact iterate (k:=fun i => k (q i)) (H:=fun i => H (q i)) (d:=fun i => d (q i)) (T:=fun a => T ⟨q a.1,a.2⟩)
    ptr (count.grow ctx.toExtends) (fun i => by rw [ctx.same];exact room _)
    (initial.grow ctx.toExtends) (step.borrow ((ctx.pick k).bind fun a => d a.1 a.2.val))

end MSSC.Edition2.Scratch
