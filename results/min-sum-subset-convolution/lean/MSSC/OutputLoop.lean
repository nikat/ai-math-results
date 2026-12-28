import MSSC.Decoder

/-!
A uniform RAM suffix for all outputs. The preparatory computation supplies
three consecutive words per output: the prefix just before the last round,
and the last two report bits. The code does not produce these reports.

The scratch registers 50 through 59 lie strictly between the last possible
output for n = 4 and the first for n = 5. They may overwrite old input cells.
Records start at 64 + 3 * 2^n, beyond both scratch and output cells.
-/

namespace MSSC.RAM

def recordAddr (n k : Nat) : Nat := 64 + 3 * 2^n + 3*k

def resultAddr (n k : Nat) : Nat := 2 + 2 * 2^n + k

def loopCounter (n k : Nat) : Int := ↑k + 1 - ↑(2^n : Nat)

def readRecord : Program :=
  [.load 50 57, .add 57 57 58, .load 51 57, .add 57 57 58,
   .load 52 57, .add 57 57 58]

def advanceOutput : Program := [.add 56 56 58, .add 59 59 58]

/-- The entry address is a literal determined by program placement alone. -/
def outputLoop (entry : Nat) : Program :=
  readRecord ++ (finishCode 50 ++ (advanceOutput ++ [.jumpLE 59 entry, .stop]))

def outputSteps (n : Nat) : Nat := 18 * 2^n + 1

structure OutputRoom (s : State) (n β : Nat) : Prop where
  high : 64 + 6 * 2^n ≤ s.high
  addressBits : n + 9 ≤ s.width
  dataBits : β + 4 ≤ s.width

/-- The tape is never modified by the suffix. -/
structure OutputRecords {n : Nat} (s : State) (β : Nat) (z o : Flags n) : Prop where
  pref : ∀ i : Index n, s.mem (recordAddr n i.val) = trackedValue (z i) (o i) β
  zeroFlag : ∀ i : Index n, s.mem (recordAddr n i.val + 1) = flagInt (z i β)
  oneFlag : ∀ i : Index n, s.mem (recordAddr n i.val + 2) = flagInt (o i β)

/-- k outputs have been written and l records have been read. -/
structure OutputRegisters (s : State) (n β k l : Nat) : Prop where
  offset : s.mem 55 = 2^(β+1)
  dst : s.mem 56 = ↑(resultAddr n k)
  src : s.mem 57 = ↑(recordAddr n l)
  one : s.mem 58 = 1
  counter : s.mem 59 = loopCounter n k

/-- Calling convention, independent of the placement of the suffix. -/
structure OutputReady {n : Nat} (s : State) (β : Nat) (z o : Flags n) : Prop where
  live : s.halted = false
  room : OutputRoom s n β
  records : OutputRecords s β z o
  regs : OutputRegisters s n β 0 0

structure OutputDone {n : Nat} (s t : State) (β : Nat) (z o : Flags n) : Prop where
  halt : t.halted = true
  decoded : output n t = recover β z o
  time : t.elapsed = s.elapsed + outputSteps n * s.width ^ 2
  high : t.high = s.high
  width : t.width = s.width
  sameSpace : space t = space s
  records : OutputRecords t β z o

private structure LoopAt {n : Nat} (s : State) (β : Nat) (z o : Flags n) (k : Nat) : Prop where
  live : s.halted = false
  room : OutputRoom s n β
  records : OutputRecords s β z o
  regs : OutputRegisters s n β k k
  done : ∀ i : Index n, i.val < k → output n s i = recover β z o i

private def Away (j : Nat) : Prop := j < 50 ∨ 59 < j

private theorem output_away {n : Nat} (i : Index n) : Away (outAddr i) := by
  unfold Away outAddr
  have hi := i.isLt
  by_cases h : n ≤ 4
  · have small := Nat.pow_le_pow_right (n := 2) (by decide) h
    omega
  · have large := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 5 ≤ n)
    omega

private theorem room_after {s t : State} {n β u : Nat}
    (r : OutputRoom s n β) (e : Effects s t u) : OutputRoom t n β := by
  constructor
  · rw [e.high]
    exact r.high
  · rw [e.width]
    exact r.addressBits
  · rw [e.width]
    exact r.dataBits

private theorem log_bound {j w : Nat} (h : j ≤ 2^w) : j.log2 ≤ w := by
  by_cases zero : j = 0
  · simp [zero]
  · have hi : 2^j.log2 ≤ 2^w := Nat.le_trans (Nat.log2_self_le zero) h
    have hlog := (Nat.le_log2 (by exact Nat.ne_of_gt (Nat.pow_pos (by decide)) : 2^w ≠ 0)).mpr hi
    rw [Nat.log2_two_pow] at hlog
    exact hlog

private theorem addr_fit {n β j : Nat} {s : State} (r : OutputRoom s n β)
    (h : j < 64 + 6 * 2^n) : FitsAddr s j := by
  have pos := Nat.pow_pos (n := n) (by decide : 0 < 2)
  have a : j ≤ 2^(n+7) := by rw [Nat.pow_add]; omega
  have logs := log_bound a
  have cap := r.addressBits
  have size := r.high
  exact ⟨by omega, by omega⟩

private theorem int_fit {s : State} {x : Int} (w : Nat) (cap : w+2 ≤ s.width)
    (lo : -(2^w) ≤ x) (hi : x ≤ 2^w) : FitsData s x := by
  have cast : ((2^w : Nat) : Int) = (2 : Int)^w := by rw [Int.natCast_pow]; rfl
  have h : x.natAbs ≤ 2^w := by omega
  exact Nat.le_trans (Nat.add_le_add_right (log_bound h) 2) cap

private theorem ptr_fit {n β : Nat} {s : State} (r : OutputRoom s n β)
    {x : Int} (lo : -↑(2^n : Nat) ≤ x) (hi : x ≤ ↑(64 + 6 * 2^n : Nat)) :
    FitsData s x := by
  have pos := Nat.pow_pos (n := n) (by decide : 0 < 2)
  have a : 64 + 6 * 2^n ≤ 2^(n+7) := by rw [Nat.pow_add]; omega
  have cast : ((2^(n+7) : Nat) : Int) = (2 : Int)^(n+7) := by rw [Int.natCast_pow]; rfl
  exact int_fit (n+7) r.addressBits (by omega) (by omega)

private theorem flag_fit {n β : Nat} {s : State} (r : OutputRoom s n β)
    (z : Bool) : FitsData s (flagInt z) := by
  have a := r.dataBits
  exact int_fit 1 (by omega) (by cases z <;> decide) (by cases z <;> decide)

private theorem pref_fit {n β : Nat} {s : State} (r : OutputRoom s n β)
    (z o : Nat → Bool) : FitsData s (trackedValue z o β) := by
  have b := r.dataBits
  have h := tracked_bounds z o β
  exact int_fit (β+1) (by omega) (by omega) (by omega)

private def writeLocal (s : State) (dst : Nat) (v : Int) : State :=
  { s with mem := fun i => if i = dst then v else s.mem i
           pc := s.pc + 1
           elapsed := s.elapsed + s.width ^ 2 }

private theorem loadLocal {s : State} {p : Program} {i j k : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .load i j)
    (a : FitsAddr s i) (b : FitsAddr s j) (c : FitsAddr s k) (d : FitsData s v)
    (ptr : s.mem j = ↑k) (eq : s.mem k = v) : step p s = writeLocal s i v := by
  subst v
  simp only [step, live, Bool.false_eq_true, ↓reduceIte, op, execute, ptr, Int.toNat_natCast,
    put, touch, writeLocal, Nat.max_eq_left a.1, Nat.max_eq_left a.2, Nat.max_eq_left b.1,
    Nat.max_eq_left b.2, Nat.max_eq_left c.1, Nat.max_eq_left c.2,
    Nat.max_eq_left (show (s.mem k).natAbs.log2 + 2 ≤ s.width from d)]

private theorem addLocal {s : State} {p : Program} {i j : Nat} {v : Int}
    (live : s.halted = false) (op : p.getD s.pc .stop = .add i i j)
    (a : FitsAddr s i) (b : FitsAddr s j) (d : FitsData s v)
    (eq : s.mem i + s.mem j = v) : step p s = writeLocal s i v := by
  subst v
  simp only [step, live, Bool.false_eq_true, ↓reduceIte, op, execute, put, touch, writeLocal,
    Nat.max_eq_left a.1, Nat.max_eq_left a.2, Nat.max_eq_left b.1, Nat.max_eq_left b.2,
    Nat.max_eq_left (show (s.mem i + s.mem j).natAbs.log2 + 2 ≤ s.width from d)]

private theorem readRecord_correct {s : State} {p : Program} {n β k : Nat}
    {z o : Flags n} (code : Contains p s.pc readRecord)
    (h : LoopAt s β z o k) (more : k < 2^n) :
    let t := run p s 6
    Effects s t 6 ∧ Ready t 50 β z o ⟨k,more⟩ ∧ OutputRegisters t n β k (k+1) ∧
      ∀ j, Away j → t.mem j = s.mem j := by
  let i : Index n := ⟨k,more⟩
  let a := recordAddr n k
  have fetch := fun m (hm : m < 6) => code m hm
  have reg := fun j (hj : j ≤ 59) => addr_fit (j := j) h.room (by omega)
  have idx := fun j (hj : j ≤ 2) => addr_fit (j := a+j) h.room (by unfold a recordAddr; omega)
  have fits := fun j (hj : j ≤ 3) => ptr_fit h.room (x := ↑(a+j)) (by omega)
    (by unfold a recordAddr; omega)
  let s₁ := writeLocal s 50 (trackedValue (z i) (o i) β)
  let s₂ := writeLocal s₁ 57 ↑(a+1)
  let s₃ := writeLocal s₂ 51 (flagInt (z i β))
  let s₄ := writeLocal s₃ 57 ↑(a+2)
  let s₅ := writeLocal s₄ 52 (flagInt (o i β))
  let s₆ := writeLocal s₅ 57 ↑(a+3)
  have h₁ : run p s 1 = s₁ :=
    loadLocal h.live (fetch 0 (by decide)) (reg 50 (by decide)) (reg 57 (by decide))
      (idx 0 (by decide)) (pref_fit h.room (z i) (o i)) h.regs.src (h.records.pref i)
  have h₂ : run p s 2 = s₂ := by
    rw [run, h₁]
    apply addLocal (s := s₁) h.live (fetch 1 (by decide)) (reg 57 (by decide))
      (reg 58 (by decide)) (fits 1 (by decide))
    simp [s₁, writeLocal, h.regs.src, h.regs.one, a]
  have da : 59 < a := by unfold a recordAddr; omega
  have h₃ : run p s 3 = s₃ := by
    rw [run, h₂]
    apply loadLocal (s := s₂) h.live (fetch 2 (by decide)) (reg 51 (by decide))
      (reg 57 (by decide)) (idx 1 (by decide)) (flag_fit h.room (z i β))
    · simp [s₂, writeLocal]
    · simp only [s₂, s₁, writeLocal, ite_eq_right (by omega : a+1 ≠ 57),
        ite_eq_right (by omega : a+1 ≠ 50)]
      exact h.records.zeroFlag i
  have h₄ : run p s 4 = s₄ := by
    rw [run, h₃]
    apply addLocal (s := s₃) h.live (fetch 3 (by decide)) (reg 57 (by decide))
      (reg 58 (by decide)) (fits 2 (by decide))
    simp [s₃, s₂, s₁, writeLocal, h.regs.one]
    omega
  have h₅ : run p s 5 = s₅ := by
    rw [run, h₄]
    apply loadLocal (s := s₄) h.live (fetch 4 (by decide)) (reg 52 (by decide))
      (reg 57 (by decide)) (idx 2 (by decide)) (flag_fit h.room (o i β))
    · simp [s₄, writeLocal]
    · simp only [s₄, s₃, s₂, s₁, writeLocal, ite_eq_right (by omega : a+2 ≠ 57),
        ite_eq_right (by omega : a+2 ≠ 51), ite_eq_right (by omega : a+2 ≠ 50)]
      exact h.records.oneFlag i
  have h₆ : run p s 6 = s₆ := by
    rw [run, h₅]
    apply addLocal (s := s₅) h.live (fetch 5 (by decide)) (reg 57 (by decide))
      (reg 58 (by decide)) (fits 3 (by decide))
    simp [s₅, s₄, s₃, s₂, s₁, writeLocal, h.regs.one]
    omega
  rw [h₆]
  have e : Effects s s₆ 6 := by
    refine ⟨rfl, h.live, ?_, rfl, rfl, rfl⟩
    simp only [s₆, s₅, s₄, s₃, s₂, s₁, writeLocal]
    omega
  have r : OutputRegisters s₆ n β k (k+1) := by
    have advance : a+3 = recordAddr n (k+1) := by unfold a recordAddr; omega
    constructor <;> simp only [s₆, s₅, s₄, s₃, s₂, s₁, writeLocal] <;>
      simp [h.regs.offset, h.regs.dst, advance, h.regs.one, h.regs.counter]
  refine ⟨e, ?_, r, ?_⟩
  · have room := h.room
    refine ⟨h.live, reg 56 (by decide), ?_, ?_, room.dataBits, ?_, ?_, ?_, r.offset, r.dst⟩
    · rw [e.high]
      have hh := room.high
      omega
    · rw [e.width]
      have hw := room.addressBits
      omega
    all_goals simp [s₆, s₅, s₄, s₃, s₂, s₁, writeLocal, i]
  · intro j away
    unfold Away at away
    simp only [s₆, s₅, s₄, s₃, s₂, s₁, writeLocal, ite_eq_right (by omega : j ≠ 50),
      ite_eq_right (by omega : j ≠ 51), ite_eq_right (by omega : j ≠ 52),
      ite_eq_right (by omega : j ≠ 57)]

private theorem advance_correct {s : State} {p : Program} {n β k : Nat}
    (code : Contains p s.pc advanceOutput) (live : s.halted = false)
    (room : OutputRoom s n β) (r : OutputRegisters s n β k (k+1)) (more : k < 2^n) :
    let t := run p s 2
    Effects s t 2 ∧ OutputRegisters t n β (k+1) (k+1) ∧
      ∀ j, Away j → t.mem j = s.mem j := by
  have reg := fun j (hj : j ≤ 59) => addr_fit (j := j) room (by omega)
  have d := ptr_fit room (x := ↑(resultAddr n (k+1))) (by omega) (by unfold resultAddr; omega)
  have c := ptr_fit room (x := loopCounter n (k+1))
    (by unfold loopCounter; omega) (by unfold loopCounter; omega)
  let s₁ := writeLocal s 56 ↑(resultAddr n (k+1))
  let s₂ := writeLocal s₁ 59 (loopCounter n (k+1))
  have h₁ : run p s 1 = s₁ := by
    apply addLocal live (code 0 (by decide)) (reg 56 (by decide)) (reg 58 (by decide)) d
    rw [r.dst, r.one]
    unfold resultAddr
    omega
  have h₂ : run p s 2 = s₂ := by
    rw [run, h₁]
    apply addLocal (s := s₁) live (code 1 (by decide)) (reg 59 (by decide)) (reg 58 (by decide)) c
    simp [s₁, writeLocal, r.counter, r.one, loopCounter]
    omega
  rw [h₂]
  refine ⟨⟨rfl, live, ?_, rfl, rfl, rfl⟩, ?_, ?_⟩
  · simp only [s₂, s₁, writeLocal]
    omega
  · constructor <;> simp [s₂, s₁, writeLocal, r.offset, r.src, r.one]
  · intro j away
    unfold Away at away
    simp only [s₂, s₁, writeLocal, ite_eq_right (by omega : j ≠ 56),
      ite_eq_right (by omega : j ≠ 59)]

private theorem iteration_body {s : State} {p : Program} {n β k : Nat}
    {z o : Flags n} (code : Contains p s.pc (outputLoop s.pc))
    (h : LoopAt s β z o k) (more : k < 2^n) :
    let t := run p s 17
    Effects s t 17 ∧ LoopAt t β z o (k+1) := by
  unfold outputLoop at code
  let i : Index n := ⟨k,more⟩
  let u := run p s 6
  let v := run p u 9
  let w := run p v 2
  obtain ⟨e₁, ready, r₁, keep₁⟩ := readRecord_correct code.left h more
  have inner : Contains p u.pc (finishCode 50) := by
    rw [show u.pc = s.pc + 6 from e₁.next]
    exact code.right.left
  obtain ⟨e₂, answer, frame⟩ := finishCode_correct inner ready
  have regs : OutputRegisters v n β k (k+1) := by
    have gap := output_away (n := n) ⟨k,more⟩
    unfold Away at gap
    have keep : ∀ j, 55 ≤ j → j ≤ 59 → v.mem j = u.mem j := by
      intro j a b
      apply frame j
      all_goals omega
    constructor
    · exact (keep 55 (by decide) (by decide)).trans r₁.offset
    · exact (keep 56 (by decide) (by decide)).trans r₁.dst
    · exact (keep 57 (by decide) (by decide)).trans r₁.src
    · exact (keep 58 (by decide) (by decide)).trans r₁.one
    · exact (keep 59 (by decide) (by decide)).trans r₁.counter
  have advance : Contains p v.pc advanceOutput := by
    rw [show v.pc = s.pc + 15 from (e₁.trans e₂).next]
    exact code.right.right.left
  obtain ⟨e₃, r₃, keep₃⟩ :=
    advance_correct advance e₂.live (room_after h.room (e₁.trans e₂)) regs more
  have e : Effects s w 17 := (e₁.trans e₂).trans e₃
  have keep : ∀ j, Away j → j ≠ outAddr i → w.mem j = s.mem j := by
    intro j away diff
    refine (keep₃ j away).trans (Eq.trans ?_ (keep₁ j away))
    unfold Away at away
    exact frame j (by omega) (by omega) (by omega) diff
  refine ⟨e, ⟨e.live, room_after h.room e, ?_, r₃, ?_⟩⟩
  · have same : ∀ j : Index n, ∀ d : Nat,
        w.mem (recordAddr n j.val + d) = s.mem (recordAddr n j.val + d) := by
      intro j d
      have hi := i.isLt
      apply keep
      · unfold Away recordAddr
        omega
      · unfold outAddr recordAddr
        omega
    exact ⟨fun j => (same j 0).trans (h.records.pref j),
      fun j => (same j 1).trans (h.records.zeroFlag j),
      fun j => (same j 2).trans (h.records.oneFlag j)⟩
  · intro j hj
    by_cases eq : j = i
    · subst j
      exact (keep₃ (outAddr i) (output_away i)).trans answer
    · have ne : j.val ≠ i.val := fun he => eq (Fin.ext he)
      have ne' : outAddr j ≠ outAddr i := by unfold outAddr; omega
      have lt : j.val < k := by change j.val ≠ k at ne; omega
      exact (keep (outAddr j) (output_away j) ne').trans (h.done j lt)

private theorem iteration {s : State} {p : Program} {n β k : Nat}
    {z o : Flags n} (code : Contains p s.pc (outputLoop s.pc))
    (h : LoopAt s β z o k) (more : k < 2^n) :
    let t := run p s 18
    LoopAt t β z o (k+1) ∧ t.pc = (if k+1 < 2^n then s.pc else s.pc+18) ∧
    t.elapsed = s.elapsed + 18 * s.width^2 ∧ t.high = s.high ∧ t.width = s.width := by
  let u := run p s 17
  obtain ⟨e, next⟩ := iteration_body code h more
  have op : p.getD u.pc .stop = .jumpLE 59 s.pc := by
    rw [show u.pc = s.pc+17 from e.next]
    exact code 17 (by change 17 < 19; decide)
  have reg : FitsAddr u 59 := addr_fit next.room (by omega)
  let t := {u with pc := if k+1 < 2^n then s.pc else s.pc+18
                   elapsed := u.elapsed + u.width^2}
  have jump : step p u = t := by
    have iffCtr : u.mem 59 ≤ 0 ↔ k+1 < 2^n := by
      rw [show u.mem 59 = loopCounter n (k+1) from next.regs.counter]
      unfold loopCounter
      omega
    have pc : u.pc + 1 = s.pc + 18 := by rw [show u.pc = s.pc+17 from e.next]
    simp only [step, show u.halted = false from e.live, Bool.false_eq_true, ↓reduceIte,
      op, execute, touch, Nat.max_eq_left reg.1, Nat.max_eq_left reg.2, pc, iffCtr, t]
  have ht : run p s 18 = t := jump
  rw [ht]
  have eq : LoopAt t β z o (k+1) := by
    refine ⟨e.live, ?_, ?_, ?_, next.done⟩
    · exact ⟨next.room.high, next.room.addressBits, next.room.dataBits⟩
    · exact ⟨next.records.pref, next.records.zeroFlag, next.records.oneFlag⟩
    · exact ⟨next.regs.offset, next.regs.dst, next.regs.src, next.regs.one, next.regs.counter⟩
  refine ⟨eq, rfl, ?_, e.high, e.width⟩
  change u.elapsed + u.width^2 = _
  rw [show u.elapsed = s.elapsed + 17 * s.width^2 from e.time,
      show u.width = s.width from e.width]
  omega

theorem run_append_steps (p : Program) (s : State) (a b : Nat) :
    run p s (a+b) = run p (run p s a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg (step p) ih

private theorem loop_invariant {s : State} {p : Program} {n β : Nat}
    {z o : Flags n} (code : Contains p s.pc (outputLoop s.pc))
    (h : OutputReady s β z o) (k : Nat) (bound : k ≤ 2^n) :
    let t := run p s (18*k)
    LoopAt t β z o k ∧ t.pc = (if k < 2^n then s.pc else s.pc+18) ∧
    t.elapsed = s.elapsed + 18*k * s.width^2 ∧ t.high = s.high ∧ t.width = s.width := by
  induction k with
  | zero =>
    have pos : 0 < 2^n := Nat.pow_pos (by decide)
    have start : LoopAt s β z o 0 := ⟨h.live, h.room, h.records, h.regs, by omega⟩
    simpa [pos, run] using start
  | succ k ih =>
    have more : k < 2^n := bound
    obtain ⟨prev, pc, time, high, width⟩ := ih (by omega)
    rw [ite_eq_left more] at pc
    have atLoop : Contains p (run p s (18*k)).pc (outputLoop (run p s (18*k)).pc) := by
      rw [pc]
      exact code
    obtain ⟨done, pc', time', high', width'⟩ := iteration atLoop prev more
    rw [Nat.mul_succ, run_append_steps]
    refine ⟨done, ?_, ?_, high'.trans high, width'.trans width⟩
    · rw [pc] at pc'
      exact pc'
    · rw [time, width] at time'
      rw [Nat.add_mul, ← Nat.add_assoc]
      exact time'

/-- Run the suffix from its entry. The output table is completely decoded.
The final stop is one charged instruction. -/
theorem outputLoop_correct {s : State} {p : Program} {n β : Nat}
    {z o : Flags n} (code : Contains p s.pc (outputLoop s.pc))
    (h : OutputReady s β z o) :
    OutputDone s (run p s (outputSteps n)) β z o := by
  let u := run p s (18 * 2^n)
  obtain ⟨done, pc, time, high, width⟩ := loop_invariant code h (2^n) (Nat.le_refl _)
  rw [ite_eq_right (by omega : ¬ (2^n < (2^n : Nat)))] at pc
  have op : p.getD u.pc .stop = .stop := by
    rw [show u.pc = s.pc+18 from pc]
    exact code 18 (by change 18 < 19; decide)
  have stop : run p s (outputSteps n) =
      {u with halted := true, elapsed := u.elapsed + u.width ^ 2} := by
    change step p u = _
    simp only [step, show u.halted = false from done.live, Bool.false_eq_true, ↓reduceIte,
      op, execute]
  rw [stop]
  refine ⟨rfl, ?_, ?_, high, width, ?_,
    ⟨done.records.pref, done.records.zeroFlag, done.records.oneFlag⟩⟩
  · funext i
    exact done.done i i.isLt
  · change u.elapsed + u.width ^ 2 = _
    rw [show u.elapsed = s.elapsed + 18 * 2^n * s.width^2 from time,
      show u.width = s.width from width, outputSteps, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · change u.high * u.width = _
    rw [show u.high = s.high from high, show u.width = s.width from width]
    rfl

theorem outputLoop_convolution {s : State} {p : Program} {n β : Nat}
    {z o : Flags n} {f g : Table n} (code : Contains p s.pc (outputLoop s.pc))
    (h : OutputReady s β z o) (hf : Bounded β f) (hg : Bounded β g)
    (ev : Certified β f g z o) :
    Convolution f g (output n (run p s (outputSteps n))) := by
  rw [(outputLoop_correct code h).decoded]
  exact certifiedConvolution hf hg ev

private theorem halted_run (p : Program) (s : State) (h : s.halted = true) (k : Nat) :
    run p s k = s := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, ih]; simp [step, h]

/-- The stated length is the first time at which the machine halts. -/
theorem outputLoop_live_before {s : State} {p : Program} {n β : Nat}
    {z o : Flags n} (code : Contains p s.pc (outputLoop s.pc))
    (h : OutputReady s β z o) (k : Nat) (earlier : k < outputSteps n) :
    (run p s k).halted = false := by
  have last := (loop_invariant code h (2^n) (Nat.le_refl _)).1.live
  unfold outputSteps at earlier
  cases hk : (run p s k).halted with
  | false => rfl
  | true =>
    have eq : run p s (18*2^n) = run p s k := by
      have joined := run_append_steps p s k (18*2^n - k)
      rw [show k + (18*2^n - k) = 18*2^n by omega] at joined
      exact joined.trans (halted_run p (run p s k) hk _)
    rw [eq, hk] at last
    contradiction

/-- Link at a statically known address. The entry state must be obtained
in the linked program, so a previous read past the prefix is not presumed
to behave as a stop. -/
def withOutputLoop (before : Program) : Program := before ++ outputLoop before.length

theorem outputLoop_after {n β : Nat} {z o : Flags n} (before : Program)
    (start : State) (k : Nat)
    (entry : (run (withOutputLoop before) start k).pc = before.length)
    (ready : OutputReady (run (withOutputLoop before) start k) β z o) :
    OutputDone (run (withOutputLoop before) start k)
      (run (withOutputLoop before) start (k + outputSteps n)) β z o := by
  rw [run_append_steps]
  apply outputLoop_correct _ ready
  rw [entry]
  simpa only [List.append_nil, withOutputLoop] using
    contains_append before (outputLoop before.length) []

-- Two records at addresses 70 and 73. The second output uses a zero flag.
#guard
  let s : State := {
    mem := fun i => match i with
      | 55 => 8 | 56 => 6 | 57 => 70 | 58 => 1 | 59 => -1
      | 70 => 2 | 73 => 4 | 74 => 1 | _ => 0
    pc := 1, high := 76, width := 11, elapsed := 0, halted := false }
  let t := run (withOutputLoop [.stop]) s (outputSteps 1)
  t.halted && t.mem 6 == -2 && t.mem 7 == 0 && t.elapsed == 4477 && space t == 836

end MSSC.RAM
