import MSSC.Setup
import MSSC.PowerLoop

/-! Set up the output pass from the values n, β in cells 0 and 1.
No precomputed powers, pointers or scratch space are required. -/
namespace MSSC.RAM

def setupCode (entry : Nat) : Program :=
  [.literal 59 0] ++ (powLoop (entry+1) 55 1 ++
    (powLoop (entry+8) 56 0 ++ setPointers))

def setupSteps (n β : Nat) := 21 + 3*(n+β)

private theorem reserveScratch {s : State} {p : Program}
    (live : s.halted = false) (cap : 10 ≤ s.width)
    (op : p.getD s.pc .stop = .literal 59 0) :
    let t := run p s 1
    t.pc = s.pc+1 ∧ t.halted = false ∧ t.high = max s.high 60 ∧
    t.width = s.width ∧ t.elapsed = s.elapsed + s.width^2 ∧
    FitsAddr t 59 ∧ ∀ j, j ≠ 59 → t.mem j = s.mem j := by
  have a : (59:Nat).log2+2 ≤ s.width := Nat.le_trans (by decide) cap
  have z : (0:Int).natAbs.log2+2 ≤ s.width := Nat.le_trans (by decide) cap
  simp only [run, step, live, Bool.false_eq_true, ↓reduceIte, op, execute, put, touch,
    Nat.max_eq_left a, Nat.max_eq_left z, FitsAddr]
  simp
  exact ⟨⟨Nat.le_max_right .., by omega⟩, fun _ h he => (h he).elim⟩

/-- The entire setup is allowed to raise the high-water mark. The old width
suffices for all intermediate products, including the doubled pointer. -/
theorem setupCode_correct {p : Program} {s : State} {n β : Nat}
    (code : Contains p s.pc (setupCode s.pc)) (live : s.halted = false)
    (w : n+β+10 ≤ s.width) (hn : s.mem 0 = ↑n) (hb : s.mem 1 = ↑β) :
    let t := run p s (setupSteps n β)
    t.pc = s.pc+27 ∧ t.halted = false ∧ t.high = max s.high (reserveEnd n + 1) ∧
    t.width = s.width ∧ t.elapsed = s.elapsed + setupSteps n β * s.width^2 ∧
    OutputRoom t n β ∧ OutputRegisters t n β 0 0 ∧
    ∀ j, 64 ≤ j → j < reserveEnd n → t.mem j = s.mem j := by
  unfold setupCode at code
  let a := run p s 1
  let b := run p a (powSteps β)
  let c := run p b (powSteps n)
  let t := run p c 12
  obtain ⟨ap,al,ah,aw,atime,ar,am⟩ := reserveScratch (p := p) live (by omega) (code 0 (by change 0 < 27; decide))
  have ac : Contains p a.pc (powLoop a.pc 55 1) := by
    rw [show a.pc = s.pc + 1 from ap]
    exact code.right.left
  have av : a.mem 1 = ↑β := (am 1 (by decide)).trans hb
  obtain ⟨bp,bl,bh,bw,btime,bv,bm⟩ := powLoop_correct ac al ar (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [show a.width = s.width from aw]; omega) av
  have base : b.pc = s.pc + 8 := by rw [show b.pc = a.pc + 7 from bp, show a.pc = _ from ap]
  have bc : Contains p b.pc (powLoop b.pc 56 0) := by
    rw [base]
    exact code.right.right.left
  have br : FitsAddr b 59 := by
    unfold FitsAddr
    rw [show b.high = _ from bh, show b.width = _ from bw]
    exact ar
  have bn : b.mem 0 = ↑n := (bm 0 (by decide) (by decide) (by decide)).trans
    ((am 0 (by decide)).trans hn)
  have bwidth : b.width = s.width := bw.trans aw
  obtain ⟨cp,cl,ch,cw,ctime,cv,cm⟩ := powLoop_correct bc bl br (by decide) (by decide)
    (by decide) (by decide) (by decide) (by rw [bwidth]; omega) bn
  have cc : Contains p c.pc setPointers := by
    rw [show c.pc = b.pc + 7 from cp, base]
    exact code.right.right.right
  have cr : FitsAddr c 59 := by
    unfold FitsAddr
    rw [show c.high = _ from ch, show c.width = _ from cw]
    exact br
  have cwidth : c.width = s.width := cw.trans bwidth
  have shift : c.mem 55 = 2^β := (cm 55 (by decide) (by decide) (by decide)).trans bv
  have size : c.mem 56 = ↑(2^n : Nat) := by rw [Int.natCast_pow]; exact cv
  obtain ⟨tp,tl,ttime,th,tw,tr,tm⟩ := setPointers_correct cc cl cr (by rwa [cwidth]) shift size
  have count : setupSteps n β = 1 + powSteps β + powSteps n + 12 := by
    unfold setupSteps powSteps; omega
  have done : run p s (setupSteps n β) = t := by
    rw [count, run_append_steps, run_append_steps, run_append_steps]
  have high : t.high = max s.high (reserveEnd n + 1) := by
    rw [show t.high = _ from th, show c.high = _ from ch, show b.high = _ from bh,
      show a.high = _ from ah]
    unfold reserveEnd
    omega
  have width : t.width = s.width := tw.trans cwidth
  rw [done]
  refine ⟨?_,tl,high,width,?_,?_,tr,?_⟩
  · rw [show t.pc = _ from tp, show c.pc = _ from cp, base]
  · rw [show t.elapsed = _ from ttime, show c.elapsed = _ from ctime, show b.elapsed = _ from btime,
      show a.elapsed = _ from atime, cwidth, bwidth, show a.width = _ from aw, count]
    simp only [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · constructor
    · rw [high]; unfold reserveEnd; omega
    · omega
    · omega
  · intro j lo hi
    exact (tm j lo hi).trans ((cm j (by omega) (by omega) (by omega)).trans
      ((bm j (by omega) (by omega) (by omega)).trans (am j (by omega))))

end MSSC.RAM
