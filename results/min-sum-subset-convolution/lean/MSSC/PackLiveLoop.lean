import MSSC.PackLiveLoopFinish

/-! Iterate a sequence of stages with one private flag per cell. The
loop invariant tracks both the current flags and the partial sums of
all updates to the destination. Initialization is charged once. -/
namespace MSSC.Edition2.Stages
open Dense Dense.Contraction RAM RAM.Flow

variable {I : Type} {S : Scope I} {C dest L k H : I → Nat}
    {T : Cursor k → Nat} {f : Cursor k → Nat → Int}
    {live : ∀ i, Nat → Fin (C i) → Bool}

private def Current (S : Scope I) (dest L : I → Nat)
    (live : ∀ i, Nat → Fin (C i) → Bool) (f : Cursor k → Nat → Int)
    (i : I) (u : Nat) (m : Mem) : Prop :=
  Increment.Current S dest L f i u m ∧ Stored m (S.h i) (C i) (live i u)

private theorem space (area : Dense.Contraction.Array S dest L H) (count : Reads S k)
    (width : Thin (S.pick k).n f) (live : ∀ i, Nat → Fin (C i) → Bool) :
    Dense.Contraction.Array (S.moment k (Current S dest L live f)) (fun i => dest i.point.1)
      (fun i => L i.point.1) (fun i => H i.point.1) := by
  let forget : Moment k (Current S dest L live f) → Moment k (Increment.Current S dest L f) :=
    fun x => ⟨x.point,x.cell,x.safe.1⟩
  have a := Increment.space area count width
  refine ⟨a.start.pre forget,a.output.pre forget,a.len.pre forget,fun i => a.room (forget i),
    fun i => a.reg (forget i),fun i => a.init (forget i),?_⟩
  obtain ⟨w,p,b⟩ := a.bound
  exact ⟨_,p.pre forget,fun i => b (forget i)⟩

private theorem run_loop (cnt : Reads S C) (count : Reads S k)
    (room : ∀ i, S.h i+C i ≤ dest i) (initial : ∀ i c, live i 0 c = true)
    (width : Thin (S.pick k).n f)
    (step : Step (S.pick k) (fun j => C j.1) (fun j => dest j.1) (fun j => L j.1) T
      (fun j => live j.1 j.2.val) (fun j => live j.1 (j.2.val+1)) f)
    (area : Dense.Contraction.Array S dest L H) :
    ∃ out, Write (S.grow H) out (fun i => C i + Increment.cost T i) ∧
      Effect S dest L (Increment.amount f) out := by
  let P := Current S dest L live f
  let blank := fun i => region (S.data i) (S.h i) (C i) (fun _ => 1)
  have top (i : I) : S.h i+C i ≤ H i :=
    Nat.le_trans (room i) (Nat.le_trans (Nat.le_add_right ..) (area.room i))
  have low (i : I) : S.h i ≤ H i := Nat.le_trans (Nat.le_add_right ..) (top i)
  have prep : Write (S.grow H) blank C :=
    Write.generate (f:=fun _ _ => 1) (Extends.self low) area.start cnt
      (fun _ => Nat.le_refl _) top (Read.literal _ 1)
  have start (i : I) : P i 0 (blank i) := by
    have := room i
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro j _
      rw [series_zero,Int.add_zero]
      exact ite_eq_right (by omega)
    · intro j hj
      exact ite_eq_right (by omega)
    · intro c
      rw [initial,ite_eq_left rfl]
      exact region_at _ _ (fun _ => 1) c.isLt
  let D := S.moment k P
  let ctx : Borrow (S.pick k) D Moment.point :=
    ⟨⟨id,fun _ _ => rfl,fun _ => rfl,fun _ => Nat.le_refl _,
      fun i j hj => i.safe.1.2 _ (.inl hj)⟩,fun _ => rfl⟩
  obtain ⟨out,cmd,⟨change,frame⟩,flags⟩ :=
    step ctx (space area count width live) (fun i => i.safe.2)
  let B := (S.grow H).update blank
  let ext : Extends S B id :=
    ⟨id,fun _ _ => rfl,fun _ => rfl,low,fun i j hj => (start i).1.2 _ (.inl hj)⟩
  have go : Write (B.moment k P) out (fun i => T i.point) := cmd
  have ok (x : Moment k P) : P x.point.1 (x.point.2.val+1) (out x) := by
    refine ⟨⟨?_,?_⟩,flags x⟩
    · intro j hj
      have e : out x (dest x.point.1+j) = x.cell (dest x.point.1+j)+f x.point j :=
        change x j hj
      rw [e,x.safe.1.1 j hj,series_next,Int.add_assoc]
    · intro j hj
      exact (frame x j hj).trans (x.safe.1.2 _ hj)
  obtain ⟨result,run,fin⟩ := Write.invariant (T:=T) (count.grow ext) start go ok
  refine ⟨result,prep.seq run,?_,fun i => (fin i).1.2⟩
  intro i j hj
  have x := (fin i).1.1 j hj
  rw [series_last] at x
  exact x

theorem loop (cnt : Reads S C) (count : Reads S k) (room : ∀ i, S.h i+C i ≤ dest i)
    (live : ∀ i, Nat → Fin (C i) → Bool) (initial : ∀ i c, live i 0 c = true)
    (f : Cursor k → Nat → Int) (T : Cursor k → Nat) (width : Thin (S.pick k).n f)
    (step : Step (S.pick k) (fun j => C j.1) (fun j => dest j.1) (fun j => L j.1) T
      (fun j => live j.1 j.2.val) (fun j => live j.1 (j.2.val+1)) f) :
    Increment S dest L (fun i => C i+fee (k i) (fun j => T ⟨i,j⟩))
      (fun i j => total (k i) (fun a => f ⟨i,a⟩ j)) := by
  refine ⟨width.total count,?_⟩
  intro U D q ctx max area
  exact run_loop (T:=fun j => T ⟨q j.1,j.2⟩) (live:=fun i => live (q i))
    (cnt.grow ctx.toExtends) (count.grow ctx.toExtends)
    (fun i => by rw [ctx.same];exact room _) (fun _ => initial _)
    (width.grow (ctx.pick k).toExtends) (fun e => step.borrow (ctx.pick k) e) area

end MSSC.Edition2.Stages
