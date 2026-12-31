import MSSC.LastRound
import MSSC.MemoryBound
import MSSC.Header
import MSSC.Normalize

/-! A target for the arithmetic part of the producer. Any nonzero integer
may witness a present tag. No plan or Boolean conversion is required of the
core. The linked code builds the calling convention and normalizes the tape. -/
namespace MSSC.RAM
open Mixed
variable {n β : Nat} {f g : Table n}

/-- The minimum in the first slot is over the separately truncated inputs.
The other two slots can contain counts with arbitrary multiplicities. -/
structure CountTape (s : State) (β : Nat) (f g : Table n) : Prop where
  pref : Convolution (halfTable β f) (halfTable β g)
    (fun i => s.mem (recordAddr n i.val))
  zero : ∀ i : Index n, s.mem (recordAddr n i.val + 1) ≠ 0 ↔
    HasLastTag β f g i (s.mem (recordAddr n i.val)) 0
  one : ∀ i : Index n, s.mem (recordAddr n i.val + 2) ≠ 0 ↔
    HasLastTag β f g i (s.mem (recordAddr n i.val)) 1

theorem LastTape.counts {s : State} (t : LastTape s β f g) : CountTape s β f g := by
  have nz {v : Int} {p : Prop} (a : FlagFor v p) : v ≠ 0 ↔ p := by
    rw [← a.2]
    rcases a.1 with h | h <;> omega
  exact ⟨t.pref, fun i => nz (t.zero i), fun i => nz (t.one i)⟩

private theorem asFlag {v : Int} {p : Prop} (a : v ≠ 0 ↔ p) :
    FlagFor (if v = 0 then 0 else 1) p := by
  unfold FlagFor
  rw [← a]
  split <;> omega

def closeCode (entry : Nat) : Program := setupCode entry ++ normalize (entry+27)

def closeSteps (n β : Nat) := setupSteps n β + normalizeSteps n

theorem closeSteps_eq (n β : Nat) :
    closeSteps n β = 23 + 3*(n+β) + 11*2^n := by
  unfold closeSteps setupSteps normalizeSteps; omega

/-- This is a live state at the start of the last 40 instructions of the
producer, with the two-word input header still intact. -/
structure CountReady (s : State) (β : Nat) (f g : Table n) : Prop where
  live : s.halted = false
  size : s.mem 0 = ↑n
  bits : s.mem 1 = ↑β
  tape : CountTape s β f g

theorem closeCode_correct {p : Program} {s : State}
    (code : Contains p s.pc (closeCode s.pc))
    (ready : CountReady s β f g) (hf : Bounded β f) (hg : Bounded β g)
    (w : n+β+10 ≤ s.width) (fits : ∀ j, FitsData s (s.mem j)) :
    let t := run p s (closeSteps n β)
    t.pc = s.pc + 40 ∧ t.high = max s.high (reserveEnd n + 1) ∧ t.width = s.width ∧
    t.elapsed = s.elapsed + closeSteps n β * s.width^2 ∧
    ∀ P : Plan n, Prepared t β (report β f g P) := by
  unfold closeCode at code
  let a := run p s (setupSteps n β)
  let t := run p a (normalizeSteps n)
  obtain ⟨ap,al,ah,aw,atime,room,regs,am⟩ :=
    setupCode_correct code.left ready.live w ready.size ready.bits
  have mem (i : Index n) (j : Nat) (hj : j < 3) :
      a.mem (recordAddr n i.val+j) = s.mem (recordAddr n i.val+j) := by
    apply am
    · unfold recordAddr; omega
    · unfold recordAddr reserveEnd
      have := i.isLt
      omega
  have ok (i : Index n) (j : Nat) (hj : j < 3) :
      FitsData a (a.mem (recordAddr n i.val+j)) := by
    rw [mem i j hj]
    unfold FitsData
    rw [show a.width = s.width from aw]
    exact fits _
  have ac : Contains p a.pc (normalize a.pc) := by
    rw [show a.pc = s.pc + 27 from ap]
    exact code.right
  obtain ⟨tp,tl,th,tw,ttime,tr,tm⟩ :=
    normalize_correct ac al room regs (fun i => ⟨ok i 1 (by decide), ok i 2 (by decide)⟩)
  unfold closeSteps
  rw [run_append_steps]
  refine ⟨?_,th.trans ah,tw.trans aw,?_,?_⟩
  · change t.pc = _
    rw [show t.pc = a.pc + 13 from tp, show a.pc = _ from ap]
  · change t.elapsed = _
    rw [show t.elapsed = _ from ttime, show a.elapsed = _ from atime, show a.width = _ from aw,
        Nat.add_mul, Nat.add_assoc]
  · intro P
    apply (prepared_iff_lastTape t β f g P hf hg).mpr
    have pref (i : Index n) : t.mem (recordAddr n i.val) = s.mem (recordAddr n i.val) :=
      (tm i).1.trans (mem i 0 (by decide))
    refine ⟨tl, ?_, tr, ?_, ?_, ?_⟩
    · constructor
      · rw [show t.high = a.high from th]; exact room.high
      · rw [show t.width = a.width from tw]; exact room.addressBits
      · rw [show t.width = a.width from tw]; exact room.dataBits
    · simpa only [pref] using ready.tape.pref
    · intro i
      rw [pref i, (tm i).2.1, mem i 1 (by decide)]
      exact asFlag (ready.tape.zero i)
    · intro i
      rw [pref i, (tm i).2.2, mem i 2 (by decide)]
      exact asFlag (ready.tape.one i)

end MSSC.RAM
