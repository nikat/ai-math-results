import MSSC.Producer
import MSSC.Greedy

/-! Explicit interface between the enumerative filter and the output
program. The RAM charge below starts *after* the preparation of records. -/
namespace MSSC.RAM
open Mixed
variable {n : Nat}

/-- A flat tape of triples at the addresses expected by the RAM loop. -/
def pack (β : Nat) (q : Report n) (a : Nat) : Int :=
  let off := a - recordAddr n 0
  if h : off / 3 < 2^n then
    let i : Index n := ⟨off / 3, h⟩
    let pre := scan q β
    if off % 3 = 0 then pre i
    else if off % 3 = 1 then flagInt (q β pre i).1
    else flagInt (q β pre i).2
  else 0

theorem pack_reads (β : Nat) (q : Report n) (i : Index n) :
    pack β q (recordAddr n i.val) = scan q β i ∧
    pack β q (recordAddr n i.val + 1) = flagInt (q β (scan q β) i).1 ∧
    pack β q (recordAddr n i.val + 2) = flagInt (q β (scan q β) i).2 := by
  have ar (j : Nat) : recordAddr n i.val + j - recordAddr n 0 = 3*i.val + j := by
    unfold recordAddr
    omega
  have at0 : recordAddr n i.val - recordAddr n 0 = 3*i.val := ar 0
  have d0 : 3*i.val/3 = i.val := by omega
  have d1 : (3*i.val+1)/3 = i.val := by omega
  have d2 : (3*i.val+2)/3 = i.val := by omega
  have r0 : 3*i.val%3 = 0 := by omega
  have r1 : (3*i.val+1)%3 = 1 := by omega
  have r2 : (3*i.val+2)%3 = 2 := by omega
  simp [pack, at0, ar, d0, d1, d2, r0, r1, r2, i.isLt]

/-- A concrete state with no prefilled output values. It is a mathematical
initialization for the suffix, distinct from RAM.initial. -/
def packed (β : Nat) (q : Report n) : State where
  mem a := if 64 ≤ a then (if recordAddr n 0 ≤ a then pack β q a else 0) else
    match a with
    | 55 => 2^(β+1)
    | 56 => ↑(resultAddr n 0)
    | 57 => ↑(recordAddr n 0)
    | 58 => 1
    | 59 => loopCounter n 0
    | _ => 0
  pc := 0
  high := 64 + 6 * 2^n
  width := n + β + 10
  elapsed := 0
  halted := false

theorem packed_prepared (β : Nat) (q : Report n) :
    Prepared (packed β q) β q := by
  have hi (i : Index n) : 64 ≤ recordAddr n i.val := by unfold recordAddr; omega
  have start (i : Index n) : recordAddr n 0 ≤ recordAddr n i.val := by unfold recordAddr; omega
  refine ⟨rfl,⟨Nat.le_refl _,?_,?_⟩,⟨rfl,rfl,rfl,rfl,rfl⟩,?_,?_,?_⟩
  · change n + 9 ≤ n + β + 10
    omega
  · change β + 4 ≤ n + β + 10
    omega
  · intro i
    simpa only [packed, hi i, start i, ↓reduceIte] using (pack_reads β q i).1
  · intro i
    have h : 64 ≤ recordAddr n i.val + 1 := by have := hi i; omega
    simpa only [packed, h, Nat.le_trans (start i) (Nat.le_add_right _ _), ↓reduceIte] using (pack_reads β q i).2.1
  · intro i
    have h : 64 ≤ recordAddr n i.val + 2 := by have := hi i; omega
    simpa only [packed, h, Nat.le_trans (start i) (Nat.le_add_right _ _), ↓reduceIte] using (pack_reads β q i).2.2

/-- The entire computation is correct. Only the fixed output suffix is
executed under RAM.run. The list sieve and packer are Lean functions. -/
theorem filtered_output (β : Nat) (f g : Table n) (hf : Bounded β f) (hg : Bounded β g) :
    let q := Greedy.reportOnly β f g (fullCover n)
    let t := run (outputLoop 0) (packed β q) (outputSteps n)
    t.halted = true ∧ Convolution f g (output n t) ∧
      t.elapsed = (18 * 2^n + 1) * (n+β+10)^2 ∧
      space t = (64 + 6 * 2^n) * (n+β+10) := by
  let q := Greedy.reportOnly β f g (fullCover n)
  have code : Contains (outputLoop 0) (packed β q).pc (outputLoop (packed β q).pc) := by
    intro i _
    change (outputLoop 0).getD (0+i) .stop = (outputLoop 0).getD i .stop
    rw [Nat.zero_add]
  have done := outputLoop_correct code (packed_prepared β q).ready
  refine ⟨done.halt, ?_, done.time.trans (Nat.zero_add _), done.sameSpace⟩
  rw [done.decoded]
  exact certifiedConvolution hf hg (Greedy.certified β f g _)

end MSSC.RAM
