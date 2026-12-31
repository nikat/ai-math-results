import MSSC.PackDispatchOneCover
import MSSC.PackDispatchOnePrice
import MSSC.PackScratchIncrement
import MSSC.PackRoundClosePositive

/-! A single-order program gives the complete program for a
sorted profile. One address scan precedes the generated order
loop. Positivity recovers exact support even with repetitions. -/
namespace MSSC.Edition2.Profile.Fixed.Single
noncomputable section
open MSSC.Edition2.Dense MSSC.Edition2.Dense.Contraction

variable {D : Design} {c digit k : ℕ} {F : Fixed D c digit}

theorem worker (h : F.Single) (hc : 2 ≤ c) (hk : 0 < k) : F.Worker k := by
  intro I S s same large A U B N l X Y Z x y z b read cap pos good dest addr dst reg init room
  let word := fun i => ((s i).code : ℤ)
  let setup := fun i => price D (s i).N (s i).i (s i).l (s i).j
  have matrix : Scan S word setup := by
    simp only [word,setup,Sample.code,same]
    exact address_program D F.base.hd F.base.N A U B N
  let m := fun i => ((s i).menu (large i)).count
  let base := S.bind word
  let ctx := View.bind S word
  let cur := View.pick base m
  let both := ctx.trans cur
  have code : Reads base (fun i => (s i).code) := Read.bound_arg S matrix.short
  have plan := (Sample.menu_program same A U B N large).view ctx
  have count : Reads base m := plan.count
  let order := fun i : Cursor m => ((s i.1).menu (large i.1)).select i.2.val
  have slots : VectorRead (base.pick m) order := (plan.view cur).select count.index
  have valid (i : Cursor m) : (List.range (s i.1).n).Perm (order i) :=
    (s i.1).menu_valid (large i.1) i.2.val
  obtain ⟨f,body,answer⟩ := run h (s:=fun i : Cursor m => s i.1) (S:=base.pick m)
    (X:=fun t => X t.1) (Y:=fun t => Y t.1) (Z:=fun t => Z t.1)
    (b:=fun t => b t.1) (dest:=fun t => dest t.1) (slots:=order)
    (fun t => same t.1) (A.view both) (U.view both) (B.view both) (N.view both)
    valid slots (code.view cur) l (x.view both) (y.view both) (z.view both)
    (read.view both) (cap.view both) (fun t => pos t.1) (fun t => good t.1)
    (addr.view both) (dst.view both) (fun t => reg t.1) (fun t => init t.1)
    (fun t => room t.1)
  have low (i : I) : S.h i ≤ dest i := (Nat.le_add_right ..).trans (room i)
  have loop := Increment.loop (dest:=dest) (L:=fun i => 2^(s i).n) count body low
  have call := matrix.increment loop low
  refine ⟨Increment.amount f,call.reprice (Poly.const _ 16)
    (fun i => menu_time hc hk (same i) (large i)),?_⟩
  intro i j
  have nn (t : Fin (m i)) : 0 ≤ f ⟨i,t⟩ j := (answer _ j).1
  refine ⟨total_nonneg nn,(total_pos_iff nn).trans ?_⟩
  apply Iff.trans _ ((s i).witnesses l (X i) (Y i) (Z i) j (large i))
  exact exists_congr fun t => (answer ⟨i,t⟩ j).2

end
end MSSC.Edition2.Profile.Fixed.Single
#print axioms MSSC.Edition2.Profile.Fixed.Single.worker
