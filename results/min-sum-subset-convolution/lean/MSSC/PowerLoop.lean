import MSSC.OutputLoop

/-! A position-dependent seven-instruction fragment for computing powers
of two. Its input is a nonnegative integer in a register, not a literal
in the program. Only the destination and registers 50 and 51 are written. -/
namespace MSSC.RAM

/-- Register 50 holds one. After k doublings, register 51 holds
1 + k - m, which is nonpositive exactly when another doubling is due.
The branch on the input bypasses all doublings when m is zero. -/
def powLoop (entry dst src : Nat) : Program :=
  [.literal dst 1, .literal 50 1, .sub 51 50 src, .jumpLE src (entry+7),
   .add dst dst dst, .add 51 51 50, .jumpLE 51 (entry+4)]

def powSteps (m : Nat) := 4 + 3*m

private def powWrite (s : State) (dst : Nat) (v : Int) : State :=
  { s with mem := fun i => if i = dst then v else s.mem i
           pc := s.pc + 1
           elapsed := s.elapsed + s.width ^ 2 }

private def powJump (s : State) (pc : Nat) : State :=
  { s with pc := pc, elapsed := s.elapsed + s.width ^ 2 }

private theorem pow_literal {s : State} {p : Program} {dst : Nat}
    (live : s.halted = false) (op : p.getD s.pc .stop = .literal dst 1)
    (a : FitsAddr s dst) (d : FitsData s 1) :
    step p s = powWrite s dst 1 := by
  simp only [step, live, Bool.false_eq_true, ↓reduceIte, op, execute, touch, put, powWrite,
    Nat.max_eq_left a.1, Nat.max_eq_left a.2, Nat.max_eq_left (show (1:Int).natAbs.log2 + 2 ≤ s.width from d)]

private theorem pow_binary {s : State} {p : Program} {i j k : Nat} {v : Int} {op : Op}
    (live : s.halted = false) (atPc : p.getD s.pc .stop = op)
    (a : FitsAddr s i) (b : FitsAddr s j) (c : FitsAddr s k) (d : FitsData s v)
    (action : execute s op = put (touch (touch {s with pc := s.pc+1} j) k) i v) :
    step p s = powWrite s i v := by
  simp only [step, live, Bool.false_eq_true, ↓reduceIte, atPc, action, put, touch, powWrite,
    Nat.max_eq_left a.1, Nat.max_eq_left a.2, Nat.max_eq_left b.1, Nat.max_eq_left b.2,
    Nat.max_eq_left c.1, Nat.max_eq_left c.2, Nat.max_eq_left (show v.natAbs.log2 + 2 ≤ s.width from d)]

private theorem pow_jump {s : State} {p : Program} {i pc target : Nat}
    (live : s.halted = false) (op : p.getD s.pc .stop = .jumpLE i target)
    (a : FitsAddr s i) (eq : (if s.mem i ≤ 0 then target else s.pc + 1) = pc) :
    step p s = powJump s pc := by
  simp only [step, live, Bool.false_eq_true, ↓reduceIte, op, execute, touch, powJump, eq,
    Nat.max_eq_left a.1, Nat.max_eq_left a.2]

private theorem pow_fits {s : State} {m : Nat} (cap : m+2 ≤ s.width)
    {v : Int} (bound : v.natAbs ≤ 2^m) : FitsData s v := by
  unfold FitsData
  have logs : v.natAbs.log2 ≤ m := by
    by_cases h : v.natAbs = 0
    · simp [h]
    · have lr := Nat.le_trans (Nat.log2_self_le h) bound
      have q := (Nat.le_log2 (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2)) : 2^m ≠ 0)).mpr lr
      rwa [Nat.log2_two_pow] at q
  omega

private theorem pow_counter {s : State} {k m : Nat} (cap : m+2 ≤ s.width) (hk : k ≤ m) :
    FitsData s (1 + (k : Int) - m) := by
  have hm : m < 2^m := Nat.lt_two_pow_self
  exact pow_fits cap (by omega)

private structure PowAt (s t : State) (dst m k : Nat) : Prop where
  pc : t.pc = s.pc + (if k < m then 4 else 7)
  live : t.halted = false
  high : t.high = s.high
  width : t.width = s.width
  time : t.elapsed = s.elapsed + powSteps k * s.width^2
  value : t.mem dst = 2^k
  one : t.mem 50 = 1
  count : t.mem 51 = 1 + (k : Int) - m
  keep : ∀ i, i ≠ dst → i ≠ 50 → i ≠ 51 → t.mem i = s.mem i

private theorem pow_start {p : Program} {s : State} {dst src m : Nat}
    (code : Contains p s.pc (powLoop s.pc dst src)) (live : s.halted = false)
    (regs : FitsAddr s 59) (dstok : dst ≤ 59) (srcok : src ≤ 59)
    (dstsafe : dst ≠ 50 ∧ dst ≠ 51) (srcsafe : src ≠ 50 ∧ src ≠ 51)
    (diff : dst ≠ src) (cap : m+2 ≤ s.width) (input : s.mem src = ↑m) :
    PowAt s (run p s (powSteps 0)) dst m 0 := by
  have fetch := fun k (hk : k < 7) => code k hk
  have one : FitsData s 1 := pow_fits cap (Nat.pow_pos (by decide))
  have cnt : FitsData s (1-(m:Int)) := by simpa using pow_counter cap (Nat.zero_le m)
  have a := regs.down (by decide : 50 ≤ 59)
  have b := regs.down (by decide : 51 ≤ 59)
  have c := regs.down srcok
  let u := powWrite s dst 1
  let v := powWrite u 50 1
  let w := powWrite v 51 (1 - (m : Int))
  have hu : run p s 1 = u := pow_literal live (fetch 0 (by decide)) (regs.down dstok) one
  have hv : run p s 2 = v := by
    rw [run, hu]
    exact pow_literal (s := u) live (fetch 1 (by decide)) a one
  have hw : run p s 3 = w := by
    rw [run, hv]
    apply pow_binary (s := v) live (fetch 2 (by decide)) b a c cnt
    have eq : v.mem 50 - v.mem src = 1 - (m:Int) := by
      simp [v,u,powWrite,srcsafe.1,Ne.symm diff,input]
    rw [← eq]
    rfl
  have hj : run p s (powSteps 0) = powJump w (s.pc + (if 0 < m then 4 else 7)) := by
    change run p s 4 = _
    rw [run, hw]
    apply pow_jump (s := w) live (fetch 3 (by decide)) c
    have read : w.mem src = ↑m := by
      simp [w,v,u,powWrite,srcsafe.1,srcsafe.2,Ne.symm diff,input]
    rw [read, show w.pc = s.pc + 3 from rfl]
    split <;> split <;> omega
  rw [hj]
  refine ⟨rfl, live, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [powJump,w,v,u,powWrite,powSteps]
    omega
  · simp [powJump,w,v,u,powWrite,dstsafe.1,dstsafe.2]
  · simp [powJump,w,v,powWrite]
  · simp [powJump,w,powWrite]
  · intro i hd ha hb
    simp [powJump,w,v,u,powWrite,hd,ha,hb]

private theorem pow_double {p : Program} {s t : State} {dst src m k : Nat}
    (code : Contains p s.pc (powLoop s.pc dst src)) (regs : FitsAddr s 59)
    (dstok : dst ≤ 59) (dstsafe : dst ≠ 50 ∧ dst ≠ 51)
    (cap : m+2 ≤ s.width) (h : PowAt s t dst m k) (more : k < m) :
    PowAt s (run p t 3) dst m (k+1) := by
  have fetch := fun j (hj : j < 7) => code j hj
  have pc : t.pc = s.pc + 4 := by rw [h.pc, ite_eq_left more]
  have reg : FitsAddr t 59 := by
    unfold FitsAddr
    rw [h.high, h.width]
    exact regs
  have a := reg.down (by decide : 50 ≤ 59)
  have b := reg.down (by decide : 51 ≤ 59)
  have d := reg.down dstok
  have width : m + 2 ≤ t.width := by rw [h.width]; exact cap
  have val : FitsData t (2^(k+1)) := by
    apply pow_fits width
    rw [Int.natAbs_pow]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) more
  have cnt := pow_counter width (show k+1 ≤ m from more)
  let u := powWrite t dst (2^(k+1))
  let v := powWrite u 51 (1 + ↑(k+1 : Nat) - (m:Int))
  have hu : run p t 1 = u := by
    have op : p.getD t.pc .stop = .add dst dst dst := by rw [pc]; exact fetch 4 (by decide)
    apply pow_binary h.live op d d d val
    have eq : t.mem dst + t.mem dst = 2^(k+1) := by
      rw [h.value, Int.pow_succ]
      omega
    rw [← eq]
    rfl
  have hv : run p t 2 = v := by
    rw [run, hu]
    have op : p.getD u.pc .stop = .add 51 51 50 := by
      rw [show u.pc = t.pc+1 from rfl, pc]
      exact fetch 5 (by decide)
    apply pow_binary (s := u) h.live op b b a cnt
    have eq : u.mem 51 + u.mem 50 = 1 + ↑(k+1 : Nat) - (m:Int) := by
      simp only [u,powWrite,ite_eq_right (Ne.symm dstsafe.1),ite_eq_right (Ne.symm dstsafe.2),h.count,h.one]
      omega
    rw [← eq]
    rfl
  have hw : run p t 3 = powJump v (s.pc + (if k+1 < m then 4 else 7)) := by
    rw [run, hv]
    have op : p.getD v.pc .stop = .jumpLE 51 (s.pc+4) := by
      rw [show v.pc = t.pc+2 from rfl, pc]
      exact fetch 6 (by decide)
    apply pow_jump (s := v) h.live op b
    have read : v.mem 51 = 1 + ↑(k+1 : Nat) - (m:Int) := by simp [v,powWrite]
    rw [read, show v.pc = t.pc + 2 from rfl, pc]
    split <;> split <;> omega
  rw [hw]
  refine ⟨rfl, h.live, h.high, h.width, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [powJump,v,u,powWrite,h.time,h.width]
    rw [show powSteps (k+1) = powSteps k + 3 by unfold powSteps; omega, Nat.add_mul]
    omega
  · simp [powJump,v,u,powWrite,dstsafe.2]
  · simp [powJump,v,u,powWrite,Ne.symm dstsafe.1,h.one]
  · simp [powJump,v,powWrite]
  · intro i hd ha hb
    simp [powJump,v,u,powWrite,hd,hb,h.keep i hd ha hb]

/-- The exponent is read from the source register. This exact accounting
includes both the initial exit test and the branch after each doubling. -/
theorem powLoop_correct {p : Program} {s : State} {dst src m : Nat}
    (code : Contains p s.pc (powLoop s.pc dst src)) (live : s.halted = false)
    (regs : FitsAddr s 59) (dstok : dst ≤ 59) (srcok : src ≤ 59)
    (dstsafe : dst ≠ 50 ∧ dst ≠ 51) (srcsafe : src ≠ 50 ∧ src ≠ 51)
    (diff : dst ≠ src) (cap : m+2 ≤ s.width) (input : s.mem src = ↑m) :
    let t := run p s (powSteps m)
    t.pc = s.pc + 7 ∧ t.halted = false ∧ t.high = s.high ∧ t.width = s.width ∧
    t.elapsed = s.elapsed + powSteps m * s.width ^ 2 ∧ t.mem dst = (2:Int)^m ∧
    ∀ i, i ≠ dst → i ≠ 50 → i ≠ 51 → t.mem i = s.mem i := by
  have inv (k : Nat) (hk : k ≤ m) : PowAt s (run p s (powSteps k)) dst m k := by
    induction k with
    | zero => exact pow_start code live regs dstok srcok dstsafe srcsafe diff cap input
    | succ k ih =>
      rw [show powSteps (k+1) = powSteps k + 3 by unfold powSteps; omega, run_append_steps]
      exact pow_double code regs dstok dstsafe cap (ih (by omega)) hk
  have done := inv m (Nat.le_refl _)
  exact ⟨by simpa using done.pc, done.live, done.high, done.width, done.time, done.value, done.keep⟩

end MSSC.RAM
