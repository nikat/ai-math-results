import MSSC.OutputLoop

/-!
Set up the five registers of the output loop from the original two-word
input header. The scratch cells at 50 through 59 may alias input cells,
so this fragment runs only after the last access to the input tables.
One extra cell just past the record tape reserves its full address range.
-/
namespace MSSC.RAM

def reserveEnd (n : Nat) := 64 + 6 * 2^n

def setPointers : Program :=
  [.add 55 55 55, .literal 58 1, .sub 59 58 56, .literal 51 64,
   .add 57 51 56, .add 56 56 56, .add 57 57 56,
   .add 56 56 58, .add 56 56 58, .add 50 57 57,
   .sub 50 50 51, .store 50 58]

private theorem setup_fit {s : State} {n : Nat} {v : Int}
    (cap : n + 10 ≤ s.width)
    (lo : -↑(2^n : Nat) ≤ v) (hi : v ≤ 128 + 6 * ↑(2^n : Nat)) : FitsData s v := by
  have pos := Nat.pow_pos (n := n) (by decide : 0 < 2)
  -- The intermediate double pointer can exceed 128 * 2^n at n = 0.
  have tight : 128 + 6 * (2^n : Nat) ≤ 2^(n+8) := by rw [Nat.pow_add]; omega
  have cast : ((2^(n+8) : Nat) : Int) = (2 : Int)^(n+8) := by rw [Int.natCast_pow]; rfl
  exact data_bound (n+8) (by omega) (by omega) (by omega)


private theorem reserve_store {s : State} {p : Program} {n : Nat}
    (live : s.halted = false) (op : p.getD s.pc .stop = .store 50 58)
    (regs : FitsAddr s 59) (w : n+10 ≤ s.width)
    (ptr : s.mem 50 = ↑(reserveEnd n)) (v : s.mem 58 = 1) :
    let t := step p s
    t.pc = s.pc+1 ∧ t.halted = false ∧ t.elapsed = s.elapsed + s.width^2 ∧
    t.high = max s.high (reserveEnd n + 1) ∧ t.width = s.width ∧
    ∀ j, j ≠ reserveEnd n → t.mem j = s.mem j := by
  have a := regs.down (by decide : 50 ≤ 59)
  have b := regs.down (by decide : 58 ≤ 59)
  have nn : (0 : Int) ≤ ↑(2^n : Nat) := Int.natCast_nonneg _
  have z : FitsData s (↑(reserveEnd n)) := setup_fit w (by omega)
    (by unfold reserveEnd; omega)
  have c : (reserveEnd n).log2 + 2 ≤ s.width := by simpa [FitsData] using z
  have d : FitsData s 1 := setup_fit w (by omega) (by omega)
  simp only [step, live, Bool.false_eq_true, ↓reduceIte, op, execute, put, touch, ptr,
    Int.toNat_natCast, v, Nat.max_eq_left a.1, Nat.max_eq_left a.2, Nat.max_eq_left b.1,
    Nat.max_eq_left b.2, Nat.max_eq_left c, Nat.max_eq_left
      (show (1:Int).natAbs.log2 + 2 ≤ s.width from d)]
  exact ⟨trivial, trivial, trivial, trivial, trivial, fun j hj => ite_eq_right hj⟩

set_option maxHeartbeats 1200000 in
theorem setPointers_correct {s : State} {p : Program} {n β : Nat}
    (code : Contains p s.pc setPointers) (live : s.halted = false)
    (regs : FitsAddr s 59) (w : n+β+10 ≤ s.width)
    (shift : s.mem 55 = 2^β) (size : s.mem 56 = ↑(2^n : Nat)) :
    let t := run p s 12
    t.pc = s.pc + 12 ∧ t.halted = false ∧ t.elapsed = s.elapsed + 12*s.width^2 ∧
    t.high = max s.high (reserveEnd n + 1) ∧ t.width = s.width ∧
    OutputRegisters t n β 0 0 ∧
    ∀ j, 64 ≤ j → j < reserveEnd n → t.mem j = s.mem j := by
  have fetch := fun i (h : i < 12) => code i h
  have nn : (0 : Int) ≤ ↑(2^n : Nat) := Int.natCast_nonneg _
  have cap : n+10 ≤ s.width := by omega
  have small := fun {v : Int} (a : -↑(2^n : Nat) ≤ v) (b : v ≤ 128 + 6 * ↑(2^n : Nat)) =>
    setup_fit cap a b
  have large : FitsData s (2^(β+1)) :=
    data_bound (β+1) (by omega) (by have h : (0:Int)<2^(β+1) := Int.pow_pos (by decide); omega)
      (Int.le_refl _)
  let m : Int := ↑(2^n : Nat)
  have r55 := regs.down (by decide : 55 ≤ 59)
  have r58 := regs.down (by decide : 58 ≤ 59)
  have r59 := regs.down (by decide : 59 ≤ 59)
  have r51 := regs.down (by decide : 51 ≤ 59)
  have r57 := regs.down (by decide : 57 ≤ 59)
  have r56 := regs.down (by decide : 56 ≤ 59)
  have r50 := regs.down (by decide : 50 ≤ 59)
  let t1 := written s 55 (2^(β+1))
  let t2 := written t1 58 (1)
  let t3 := written t2 59 (1-m)
  let t4 := written t3 51 (64)
  let t5 := written t4 57 (64+m)
  let t6 := written t5 56 (2*m)
  let t7 := written t6 57 (64+3*m)
  let t8 := written t7 56 (1+2*m)
  let t9 := written t8 56 (2+2*m)
  let t10 := written t9 50 (128+6*m)
  let t11 := written t10 50 (64+6*m)
  have h1 : run p s 1 = t1 := by
    apply add_step (s := s) (v := 2^(β+1)) live (fetch 0 (by decide)) r55 r55 r55
      large
    rw [shift, Int.pow_succ]; omega
  have h2 : run p s 2 = t2 := by
    rw [run, h1]
    exact literal_step (s := t1) (v := 1) live (fetch 1 (by decide)) r58
      (small (by omega) (by omega))
  have h3 : run p s 3 = t3 := by
    rw [run, h2]
    apply sub_step (s := t2) (v := 1-m) live (fetch 2 (by decide)) r59 r58 r56
      (small (by omega) (by omega))
    simp [t2, t1, written, size, m] <;> omega
  have h4 : run p s 4 = t4 := by
    rw [run, h3]
    exact literal_step (s := t3) (v := 64) live (fetch 3 (by decide)) r51
      (small (by omega) (by omega))
  have h5 : run p s 5 = t5 := by
    rw [run, h4]
    apply add_step (s := t4) (v := 64+m) live (fetch 4 (by decide)) r57 r51 r56
      (small (by omega) (by omega))
    simp [t4, t3, t2, t1, written, size, m] <;> omega
  have h6 : run p s 6 = t6 := by
    rw [run, h5]
    apply add_step (s := t5) (v := 2*m) live (fetch 5 (by decide)) r56 r56 r56
      (small (by omega) (by omega))
    simp [t5, t4, t3, t2, t1, written, size, m] <;> omega
  have h7 : run p s 7 = t7 := by
    rw [run, h6]
    apply add_step (s := t6) (v := 64+3*m) live (fetch 6 (by decide)) r57 r57 r56
      (small (by omega) (by omega))
    simp [t6, t5, t4, t3, t2, t1, written, m] <;> omega
  have h8 : run p s 8 = t8 := by
    rw [run, h7]
    apply add_step (s := t7) (v := 1+2*m) live (fetch 7 (by decide)) r56 r56 r58
      (small (by omega) (by omega))
    simp [t7, t6, t5, t4, t3, t2, t1, written, m] <;> omega
  have h9 : run p s 9 = t9 := by
    rw [run, h8]
    apply add_step (s := t8) (v := 2+2*m) live (fetch 8 (by decide)) r56 r56 r58
      (small (by omega) (by omega))
    simp [t8, t7, t6, t5, t4, t3, t2, t1, written, m] <;> omega
  have h10 : run p s 10 = t10 := by
    rw [run, h9]
    apply add_step (s := t9) (v := 128+6*m) live (fetch 9 (by decide)) r50 r57 r57
      (small (by omega) (by omega))
    simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, written, m] <;> omega
  have h11 : run p s 11 = t11 := by
    rw [run, h10]
    apply sub_step (s := t10) (v := 64+6*m) live (fetch 10 (by decide)) r50 r50 r51
      (small (by omega) (by omega))
    simp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, written, m] <;> omega
  have ptr : t11.mem 50 = ↑(reserveEnd n) := by simp [t11, written, m, reserveEnd]
  have val : t11.mem 58 = 1 := by simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, written]
  obtain ⟨pc,ok,time,hi,wi,keep⟩ := reserve_store (s := t11) live (fetch 11 (by decide))
    regs cap ptr val
  rw [run, h11]
  refine ⟨pc,ok,?_,hi,wi,?_,?_⟩
  · rw [time]
    simp only [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, written]
    omega
  · have fixed (j : Nat) (hj : j ≤ 59) := keep j (by unfold reserveEnd; omega)
    constructor <;> rw [fixed _ (by decide)] <;>
      simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, written, m, resultAddr, recordAddr, loopCounter] <;> omega
  · intro j low high
    rw [keep j (by omega)]
    simp [t11, t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, written, show j ≠ 50 by omega,
      show j ≠ 51 by omega, show j ≠ 55 by omega, show j ≠ 56 by omega,
      show j ≠ 57 by omega, show j ≠ 58 by omega, show j ≠ 59 by omega]

end MSSC.RAM
