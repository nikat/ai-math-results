import MSSC.PackIncrement

/-! Compose array increments in a loop. The accumulated effect is
a mathematical sum and the time charge includes each recorded
price plus one for the iteration. -/
namespace MSSC.Edition2.Increment
open Dense Dense.Contraction RAM RAM.Flow

variable {I : Type} {S : Scope I} {dest L H k : I → Nat}
    {T : Cursor k → Nat} {v : Cursor k → Nat → Int}

def amount (v : Cursor k → Nat → Int) (i : I) (j : Nat) :=
  total (k i) fun z => v ⟨i,z⟩ j

def cost (T : Cursor k → Nat) (i : I) := fee (k i) fun z => T ⟨i,z⟩

theorem run_loop (count : Reads S k)
    (step : Increment (S.pick k) (fun i => dest i.1) (fun i => L i.1) T v)
    (area : Dense.Contraction.Array S dest L H) (room : ∀ i, S.h i ≤ dest i) :
    ∃ out, Write (S.grow H) out (cost T) ∧ Effect S dest L (amount v) out := by
  have possible := space area count step.width
  obtain ⟨out,cmd,change,frame⟩ := step.run (cursor S dest L v) possible
  let P := Current S dest L v
  have go : Write ((S.grow H).moment k P) out (fun i => T i.point) := cmd
  have ok (x : Moment k P) : P x.point.1 (x.point.2.val+1) (out x) := by
    refine ⟨?_,?_⟩
    · intro j hj
      change out x (dest x.point.1+j) = _
      have e : out x (dest x.point.1+j) = x.cell (dest x.point.1+j)+v x.point j :=
        change x j hj
      rw [e,x.safe.1 j hj,series_next,Int.add_assoc]
    · intro j hj
      exact (frame x j hj).trans (x.safe.2 _ hj)
  have max (i : I) : S.h i ≤ H i := by
    have := area.room i
    have := room i
    omega
  obtain ⟨result,run,fin⟩ := Write.invariant (T:=T) (count.grow (Extends.self max))
    (initial S dest L v) go ok
  refine ⟨result,run,?_,fun i => (fin i).2⟩
  intro i j hj
  have x := (fin i).1 j hj
  rw [series_last] at x
  exact x

theorem loop (count : Reads S k)
    (step : Increment (S.pick k) (fun i => dest i.1) (fun i => L i.1) T v)
    (room : ∀ i, S.h i ≤ dest i) :
    Increment S dest L (cost T) (amount v) := by
  refine ⟨step.width.total count,?_⟩
  intro U D q ctx max area
  exact run_loop (count.grow ctx.toExtends) (step.borrow (ctx.pick k)) area
    (fun i => by rw [ctx.same];exact room _)

end MSSC.Edition2.Increment
