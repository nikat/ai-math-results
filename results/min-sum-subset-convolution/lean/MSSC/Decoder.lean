import MSSC.Machine

/-!
Straight-line fragments for one refinement step and the final signed write.
Register operands are program literals. The output address is indirect.
The contracts require a running state whose reserved space and width cover
all registers and all values written by the fragment.
-/

namespace MSSC.RAM

/-- The instructions at pc agree with the given fragment. -/
def Contains (p : Program) (pc : Nat) (code : Program) : Prop :=
  ∀ i, i < code.length → p.getD (pc + i) .stop = code.getD i .stop

theorem contains_append (before code after : Program) :
    Contains (before ++ code ++ after) before.length code := by
  intro i hi
  simp only [List.append_assoc, List.getD]
  rw [List.getElem?_append_right (by omega : before.length ≤ before.length + i)]
  rw [Nat.add_sub_cancel_left, List.getElem?_append_left hi]

/-- Addresses below the high-water mark that already fit the word width. -/
def FitsAddr (s : State) (i : Nat) : Prop := i + 1 ≤ s.high ∧ i.log2 + 2 ≤ s.width

def FitsData (s : State) (v : Int) : Prop := v.natAbs.log2 + 2 ≤ s.width

private theorem log_mono {a b : Nat} (le : a ≤ b) : a.log2 ≤ b.log2 := by
  by_cases h : a = 0
  · simp [h]
  · exact (Nat.le_log2 (by omega : b ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le h) le)

theorem FitsAddr.down {s : State} {i j : Nat} (h : FitsAddr s i) (le : j ≤ i) :
    FitsAddr s j :=
  ⟨Nat.le_trans (Nat.add_le_add_right le 1) h.1,
   Nat.le_trans (Nat.add_le_add_right (log_mono le) 2) h.2⟩

theorem FitsData.down {s : State} {u v : Int} (h : FitsData s v) (lo : 0 ≤ u) (le : u ≤ v) :
    FitsData s u := by
  have a := Int.natAbs_of_nonneg lo
  have b := Int.natAbs_of_nonneg (Int.le_trans lo le)
  have n : u.natAbs ≤ v.natAbs := by omega
  exact Nat.le_trans (Nat.add_le_add_right (log_mono n) 2) h

/-- A single write whose operands and result fit the existing envelope. -/
private def written (s : State) (dst : Nat) (v : Int) : State :=
  { s with mem := fun i => if i = dst then v else s.mem i
           pc := s.pc + 1
           elapsed := s.elapsed + s.width ^ 2 }

private theorem literal_step {s : State} {p : Program} {i : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .literal i v)
    (a : FitsAddr s i) (d : FitsData s v) :
    step p s = written s i v := by
  simp only [step, live, Bool.false_eq_true, ↓reduceIte, op, execute, put, touch, written, Nat.max_eq_left a.1,
    Nat.max_eq_left a.2, Nat.max_eq_left (show v.natAbs.log2 + 2 ≤ s.width from d)]

private theorem binary_step {s : State} {p : Program} {i j k : Nat} {v : Int} {op : Op}
    (live : s.halted = false) (atPc : p.getD s.pc .stop = op)
    (action : execute s op = put (touch (touch {s with pc := s.pc+1} j) k) i v)
    (a : FitsAddr s i) (b : FitsAddr s j) (c : FitsAddr s k) (d : FitsData s v) :
    step p s = written s i v := by
  simp only [step, live, Bool.false_eq_true, ↓reduceIte, atPc, action, put, touch, written, Nat.max_eq_left a.1,
    Nat.max_eq_left a.2, Nat.max_eq_left b.1, Nat.max_eq_left b.2, Nat.max_eq_left c.1,
    Nat.max_eq_left c.2, Nat.max_eq_left (show v.natAbs.log2 + 2 ≤ s.width from d)]

private theorem add_step {s : State} {p : Program} {i j k : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .add i j k)
    (a : FitsAddr s i) (b : FitsAddr s j) (c : FitsAddr s k) (d : FitsData s v)
    (eq : s.mem j + s.mem k = v) : step p s = written s i v := by
  subst v
  exact binary_step live op rfl a b c d

private theorem sub_step {s : State} {p : Program} {i j k : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .sub i j k)
    (a : FitsAddr s i) (b : FitsAddr s j) (c : FitsAddr s k) (d : FitsData s v)
    (eq : s.mem j - s.mem k = v) : step p s = written s i v := by
  subst v
  exact binary_step live op rfl a b c d

private theorem mul_step {s : State} {p : Program} {i j k : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .mul i j k)
    (a : FitsAddr s i) (b : FitsAddr s j) (c : FitsAddr s k) (d : FitsData s v)
    (eq : s.mem j * s.mem k = v) : step p s = written s i v := by
  subst v
  exact binary_step live op rfl a b c d

private theorem store_step {s : State} {p : Program} {i j k : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .store j k)
    (a : FitsAddr s i) (b : FitsAddr s j) (c : FitsAddr s k) (d : FitsData s v)
    (addr : (s.mem j).toNat = i) (eq : s.mem k = v) : step p s = written s i v := by
  subst v
  subst i
  exact binary_step live op rfl a b c d

def flagInt (z : Bool) : Int := if z then 1 else 0

private theorem flagChoice (z o : Bool) :
    (1 - flagInt z) * (2 - flagInt o) = digitChoice z o := by
  cases z <;> cases o <;> decide

/-- b holds h. Registers b+1 and b+2 hold flags for increments 0 and 1.
The last two registers are scratch. The code evaluates 2h + (1-z)(2-o). -/
def refineCode (b : Nat) : Program :=
  [.literal (b+3) 1,
   .sub (b+4) (b+3) (b+1),
   .add (b+3) (b+3) (b+3),
   .sub (b+3) (b+3) (b+2),
   .mul (b+4) (b+4) (b+3),
   .add b b b,
   .add b b (b+4)]

/-- Control and resource effects of a straight-line fragment. -/
structure Effects (s t : State) (steps : Nat) : Prop where
  next : t.pc = s.pc + steps
  live : t.halted = false
  time : t.elapsed = s.elapsed + steps * s.width ^ 2
  high : t.high = s.high
  width : t.width = s.width
  sameSpace : space t = space s

/-- A correctly loaded prefix and two flags suffice for one refinement.
The instruction count and unchanged memory outside the three writes are exact. -/
theorem refineCode_correct {p : Program} {s : State} {b : Nat} {h : Int} {z o : Bool}
    (code : Contains p s.pc (refineCode b)) (live : s.halted = false)
    (regs : FitsAddr s (b+4)) (cap : FitsData s (2*h+2)) (lo : 0 ≤ h)
    (pref : s.mem b = h) (hz : s.mem (b+1) = flagInt z) (ho : s.mem (b+2) = flagInt o) :
    let t := run p s 7
    Effects s t 7 ∧ t.mem b = 2*h + digitChoice z o ∧
      ∀ i, i ≠ b → i ≠ b+3 → i ≠ b+4 → t.mem i = s.mem i := by
  have rb := regs.down (by omega : b ≤ b+4)
  have rz := regs.down (by omega : b+1 ≤ b+4)
  have ro := regs.down (by omega : b+2 ≤ b+4)
  have rt := regs.down (by omega : b+3 ≤ b+4)
  have bz : 0 ≤ flagInt z ∧ flagInt z ≤ 1 := by cases z <;> decide
  have bo : 0 ≤ flagInt o ∧ flagInt o ≤ 1 := by cases o <;> decide
  have bd : 0 ≤ digitChoice z o ∧ digitChoice z o ≤ 2 := by cases z <;> cases o <;> decide
  have fetch := fun i (hi : i < 7) => code i hi
  let s₁ := written s (b+3) 1
  let s₂ := written s₁ (b+4) (1 - flagInt z)
  let s₃ := written s₂ (b+3) 2
  let s₄ := written s₃ (b+3) (2 - flagInt o)
  let s₅ := written s₄ (b+4) (digitChoice z o)
  let s₆ := written s₅ b (2*h)
  let s₇ := written s₆ b (2*h + digitChoice z o)
  have h₁ : run p s 1 = s₁ :=
    literal_step (v := 1) live (fetch 0 (by decide)) rt (cap.down (by decide) (by omega))
  have h₂ : run p s 2 = s₂ := by
    rw [run, h₁]
    apply sub_step (s := s₁) (v := 1 - flagInt z) live (fetch 1 (by decide)) regs rt rz
      (cap.down (by omega) (by omega))
    simp [s₁, written, hz]
  have h₃ : run p s 3 = s₃ := by
    rw [run, h₂]
    apply add_step (s := s₂) (v := 2) live (fetch 2 (by decide)) rt rt rt
      (cap.down (by decide) (by omega))
    simp [s₂, s₁, written]
  have h₄ : run p s 4 = s₄ := by
    rw [run, h₃]
    apply sub_step (s := s₃) (v := 2 - flagInt o) live (fetch 3 (by decide)) rt rt ro
      (cap.down (by omega) (by omega))
    simp [s₃, s₂, s₁, written, ho]
  have h₅ : run p s 5 = s₅ := by
    rw [run, h₄]
    apply mul_step (s := s₄) (v := digitChoice z o) live (fetch 4 (by decide)) regs regs rt
      (cap.down (by omega) (by omega))
    simpa [s₄, s₃, s₂, written] using flagChoice z o
  have h₆ : run p s 6 = s₆ := by
    rw [run, h₅]
    apply add_step (s := s₅) (v := 2*h) live (fetch 5 (by decide)) rb rb rb
      (cap.down (by omega) (by omega))
    simp [s₅, s₄, s₃, s₂, s₁, written, pref]
    omega
  have h₇ : run p s 7 = s₇ := by
    rw [run, h₆]
    apply add_step (s := s₆) (v := 2*h + digitChoice z o) live (fetch 6 (by decide)) rb rb regs
      (cap.down (by omega) (by omega))
    simp [s₆, s₅, written]
  rw [h₇]
  refine ⟨⟨rfl, live, ?_, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp only [s₇, s₆, s₅, s₄, s₃, s₂, s₁, written]
    omega
  · simp [s₇, written]
  · intro i hi ht hu
    simp [s₇, s₆, s₅, s₄, s₃, s₂, s₁, written, hi, ht, hu]

theorem tracked_bounds (z o : Nat → Bool) (k : Nat) :
    0 ≤ trackedValue z o k ∧ trackedValue z o k ≤ 2^(k+1) - 2 := by
  induction k with
  | zero => simp [trackedValue]
  | succ k ih =>
    have bd : 0 ≤ digitChoice (z k) (o k) ∧ digitChoice (z k) (o k) ≤ 2 := by
      cases z k <;> cases o k <;> decide
    rw [trackedValue, Int.pow_succ 2 (k+1)]
    omega

private theorem data_bound {s : State} {x : Int} (w : Nat) (cap : w+2 ≤ s.width)
    (lo : -(2^w) ≤ x) (hi : x ≤ 2^w) : FitsData s x := by
  have cast : ((2^w : Nat) : Int) = (2 : Int)^w := by rw [Int.natCast_pow]; rfl
  have h : x.natAbs ≤ 2^w := by omega
  have logs := log_mono h
  rw [Nat.log2_two_pow] at logs
  unfold FitsData
  omega

/-- At round k a width of k+4 bits suffices for the refinement arithmetic. -/
theorem refineTracked {p : Program} {s : State} {b : Nat}
    (z o : Nat → Bool) (k : Nat)
    (code : Contains p s.pc (refineCode b)) (live : s.halted = false)
    (regs : FitsAddr s (b+4)) (cap : k+4 ≤ s.width)
    (pref : s.mem b = trackedValue z o k)
    (hz : s.mem (b+1) = flagInt (z k)) (ho : s.mem (b+2) = flagInt (o k)) :
    let t := run p s 7
    Effects s t 7 ∧ t.mem b = trackedValue z o (k+1) ∧
      ∀ i, i ≠ b → i ≠ b+3 → i ≠ b+4 → t.mem i = s.mem i := by
  have h := tracked_bounds z o k
  have d : FitsData s (2 * trackedValue z o k + 2) := by
    apply data_bound (k+2) cap
    · have hp : 0 < (2 : Int)^(k+2) := Int.pow_pos (by decide)
      omega
    · rw [Int.pow_succ 2 (k+1)]
      omega
  exact refineCode_correct code live regs d h.1 pref hz ho

/-- Registers b+5 and b+6 hold the signed offset and destination pointer.
They are preserved by the refinement fragment. -/
def emitCode (b : Nat) : Program :=
  [.sub b b (b+5), .store (b+6) b]

theorem emitCode_correct {p : Program} {s : State} {b dst : Nat} {v offset : Int}
    (code : Contains p s.pc (emitCode b)) (live : s.halted = false)
    (regs : FitsAddr s (b+6)) (addr : FitsAddr s dst) (cap : FitsData s (v-offset))
    (pref : s.mem b = v) (shift : s.mem (b+5) = offset) (ptr : s.mem (b+6) = ↑dst) :
    let t := run p s 2
    Effects s t 2 ∧ t.mem dst = v-offset ∧
      ∀ i, i ≠ b → i ≠ dst → t.mem i = s.mem i := by
  have rb := regs.down (by omega : b ≤ b+6)
  have rs := regs.down (by omega : b+5 ≤ b+6)
  let s₁ := written s b (v-offset)
  let s₂ := written s₁ dst (v-offset)
  have h₁ : run p s 1 = s₁ := by
    apply sub_step (s := s) (v := v-offset) live (code 0 (by simp [emitCode])) rb rb rs cap
    rw [pref, shift]
  have h₂ : run p s 2 = s₂ := by
    rw [run, h₁]
    apply store_step (s := s₁) (v := v-offset) live (code 1 (by simp [emitCode])) addr regs rb cap
    · simp [s₁, written, ptr]
    · simp [s₁, written]
  rw [h₂]
  refine ⟨⟨rfl, live, ?_, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp only [s₂, s₁, written]
    omega
  · simp [s₂, written]
  · intro i hi hj
    simp [s₂, s₁, written, hi, hj]

def outAddr {n : Nat} (i : Index n) : Nat := 2 + 2 * 2^n + i.val

theorem output_address_fits {n : Nat} {s : State} (i : Index n)
    (high : 2 + 3 * 2^n ≤ s.high) (width : n + 5 ≤ s.width) : FitsAddr s (outAddr i) := by
  have hi := i.isLt
  have a : outAddr i ≤ 2^(n+3) := by
    unfold outAddr
    rw [Nat.pow_add]
    omega
  have logs := log_mono a
  rw [Nat.log2_two_pow] at logs
  exact ⟨by unfold outAddr; omega, by omega⟩

theorem Contains.left {p first second : Program} {pc : Nat}
    (code : Contains p pc (first ++ second)) : Contains p pc first := by
  intro i hi
  have h := code i (by rw [List.length_append]; omega)
  simp only [List.getD, List.getElem?_append_left hi] at h
  exact h

theorem Contains.right {p first second : Program} {pc : Nat}
    (code : Contains p pc (first ++ second)) : Contains p (pc + first.length) second := by
  intro i hi
  have h := code (first.length+i) (by rw [List.length_append]; omega)
  simp only [List.getD] at h
  rw [List.getElem?_append_right (by omega : first.length ≤ first.length + i),
      Nat.add_sub_cancel_left] at h
  rw [Nat.add_assoc]
  exact h

theorem Effects.trans {s t u : State} {a b : Nat} (h : Effects s t a) (k : Effects t u b) :
    Effects s u (a+b) where
  next := by rw [k.next, h.next, Nat.add_assoc]
  live := k.live
  time := by rw [k.time, h.time, h.width, Nat.add_mul, Nat.add_assoc]
  high := k.high.trans h.high
  width := k.width.trans h.width
  sameSpace := k.sameSpace.trans h.sameSpace

/-- A constant-size decoder for the last refinement and output store. -/
def finishCode (b : Nat) : Program := refineCode b ++ emitCode b

/-- This is a calling convention. It does not assert that any particular
backend has computed the earlier prefix or supplied the two flag bits. -/
structure Ready {n : Nat} (s : State) (b β : Nat) (z o : Flags n) (i : Index n) : Prop where
  live : s.halted = false
  regs : FitsAddr s (b+6)
  outputs : 2 + 3 * 2^n ≤ s.high
  addrWidth : n + 5 ≤ s.width
  dataWidth : β + 4 ≤ s.width
  pref : s.mem b = trackedValue (z i) (o i) β
  zeroFlag : s.mem (b+1) = flagInt (z i β)
  oneFlag : s.mem (b+2) = flagInt (o i β)
  offset : s.mem (b+5) = 2^(β+1)
  ptr : s.mem (b+6) = ↑(outAddr i)

/-- For arbitrary n and β the same nine operations handle one output.
Only the accumulator, two scratch cells and the destination can change. -/
theorem finishCode_correct {p : Program} {s : State} {n b β : Nat}
    {z o : Flags n} {i : Index n}
    (code : Contains p s.pc (finishCode b)) (call : Ready s b β z o i) :
    let t := run p s 9
    Effects s t 9 ∧ output n t i = recover β z o i ∧
      ∀ j, j ≠ b → j ≠ b+3 → j ≠ b+4 → j ≠ outAddr i → t.mem j = s.mem j := by
  unfold finishCode at code
  let t := run p s 7
  obtain ⟨first, pref, kept⟩ :=
    refineTracked (z i) (o i) β code.left call.live (call.regs.down (by omega))
      call.dataWidth call.pref call.zeroFlag call.oneFlag
  have tail : Contains p t.pc (emitCode b) := by
    rw [show t.pc = s.pc + 7 from first.next]
    exact code.right
  have rt : FitsAddr t (b+6) := by
    unfold FitsAddr
    rw [show t.high = s.high from first.high, show t.width = s.width from first.width]
    exact call.regs
  have dest : FitsAddr t (outAddr i) := by
    apply output_address_fits
    · rw [show t.high = s.high from first.high]
      exact call.outputs
    · rw [show t.width = s.width from first.width]
      exact call.addrWidth
  have cap : FitsData t (trackedValue (z i) (o i) (β+1) - 2^(β+1)) := by
    have bd := tracked_bounds (z i) (o i) (β+1)
    rw [Int.pow_succ 2 (β+1)] at bd
    apply data_bound (β+1)
    · rw [show t.width = s.width from first.width]
      have hw := call.dataWidth
      omega
    · omega
    · omega
  have shift : t.mem (b+5) = 2^(β+1) :=
    (kept (b+5) (by omega) (by omega) (by omega)).trans call.offset
  have ptr : t.mem (b+6) = ↑(outAddr i) :=
    (kept (b+6) (by omega) (by omega) (by omega)).trans call.ptr
  obtain ⟨second, ans, other⟩ :=
    emitCode_correct tail first.live rt dest cap pref shift ptr
  refine ⟨first.trans second, ans, ?_⟩
  intro j hb h₃ h₄ hd
  exact (other j hb hd).trans (kept j hb h₃ h₄)

/-- With certified reports, the decoded output is the minimum over all cuts. -/
theorem finishCode_minimum {p : Program} {s : State} {n b β : Nat}
    {z o : Flags n} {i : Index n} {f g : Table n}
    (code : Contains p s.pc (finishCode b)) (call : Ready s b β z o i)
    (hf : Bounded β f) (hg : Bounded β g) (ev : Certified β f g z o) :
    MinimumOn (Valid i) (fun a => f a + g (other i a)) (output n (run p s 9) i) := by
  rw [(finishCode_correct code call).2.1]
  exact certifiedConvolution hf hg ev i

/-- With scratch cells below the output area, all other outputs are preserved. -/
theorem finishCode_other_output {p : Program} {s : State} {n b β : Nat}
    {z o : Flags n} {i : Index n}
    (code : Contains p s.pc (finishCode b)) (call : Ready s b β z o i)
    (separate : b+4 < 2 + 2 * 2^n) (j : Index n) (different : j ≠ i) :
    output n (run p s 9) j = output n s j := by
  have hne : j.val ≠ i.val := fun h => different (Fin.ext h)
  apply (finishCode_correct code call).2.2 (outAddr j) <;> unfold outAddr <;> omega

-- A signed write at a nonzero program counter. 2 * 2 + 2 - 8 = -2.
#guard
  let s : State := {
    mem := fun i => if i = 12 then 2 else if i = 17 then 8 else if i = 18 then 7 else 0
    pc := 1, high := 19, width := 13, elapsed := 0, halted := false }
  let t := run ([.stop] ++ finishCode 12 ++ [.stop]) s 9
  t.mem 7 == -2 && t.pc == 10 && t.elapsed == 1521 && space t == 247

end MSSC.RAM
