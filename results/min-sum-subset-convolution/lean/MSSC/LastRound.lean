import MSSC.Producer

/-!
A plan-independent specification of the three words needed at each output.
The first word is the minimum after dropping the low bit from each shifted
operand separately. Both tags range over *all* minimizers of that problem.
-/

namespace MSSC.RAM
open Mixed
variable {n : Nat}

def halfTable (β : Nat) (f : Table n) : Table n :=
  fun a => (f a + 2^β) / 2

def HasLastTag (β : Nat) (f g : Table n) (i : Index n) (m b : Int) : Prop :=
  ∃ a, Valid i a ∧ halfTable β f a + halfTable β g (other i a) = m ∧
    (f a + 2^β) % 2 + (g (other i a) + 2^β) % 2 = b

/-- A numeric bit is set exactly for the specified event. -/
def FlagFor (v : Int) (event : Prop) : Prop :=
  (v = 0 ∨ v = 1) ∧ (v = 1 ↔ event)

/-- Only the contents of the tape matter. There is no cell cover, plan,
intermediate scan, or constraint on the computation that writes the tape. -/
structure LastTape (s : State) (β : Nat) (f g : Table n) : Prop where
  pref : Convolution (halfTable β f) (halfTable β g)
    (fun i => s.mem (recordAddr n i.val))
  zero : ∀ i : Index n, FlagFor (s.mem (recordAddr n i.val + 1))
    (HasLastTag β f g i (s.mem (recordAddr n i.val)) 0)
  one : ∀ i : Index n, FlagFor (s.mem (recordAddr n i.val + 2))
    (HasLastTag β f g i (s.mem (recordAddr n i.val)) 1)

theorem LastTape.congr {s t : State} {β : Nat} {f g : Table n}
    (h : LastTape s β f g)
    (same : ∀ i : Index n, ∀ j : Nat, j < 3 →
      t.mem (recordAddr n i.val + j) = s.mem (recordAddr n i.val + j)) :
    LastTape t β f g := by
  have base (i : Index n) : t.mem (recordAddr n i.val) =
      s.mem (recordAddr n i.val) := same i 0 (by decide)
  constructor
  · simpa only [base] using h.pref
  · intro i
    rw [base i, same i 1 (by decide)]
    exact h.zero i
  · intro i
    rw [base i, same i 2 (by decide)]
    exact h.one i

private theorem flagFor_iff {event : Prop} {b : Bool} (v : Int)
    (spec : b = true ↔ event) : FlagFor v event ↔ v = flagInt b := by
  unfold FlagFor
  rw [← spec]
  cases b <;> simp [flagInt] <;> omega

private theorem penultimate {α : Type} (β : Nat) (f : α → Int) (a : α)
    (hf : -(2 ^ β) < f a ∧ f a < 2 ^ β) :
    prefixValue (signedDigits β f) β a = (f a + 2^β) / 2 := by
  have eq := decodeSigned β f a ⟨Int.le_of_lt hf.1, hf.2⟩
  rw [prefixValue] at eq
  have hb : IsDigit (signedDigits β f β a) :=
    digitAtBound (β+1) (f a + 2^β) β
  unfold IsDigit at hb
  omega

private theorem lastBit {α : Type} (β : Nat) (f : α → Int) (a : α) :
    signedDigits β f β a = (f a + 2^β) % 2 := by
  simp only [signedDigits, inputDigits, digitAt, ↓reduceIte]

/-- Recover each round's exact existential meaning from the certificate.
The lower bound at round k only uses earlier reports. -/
theorem certified_rounds {β : Nat} {f g : Table n} {z o : Flags n}
    (ev : Certified β f g z o) (i : Index n) (k : Nat) (hk : k < β+1) :
    RoundCorrect (Valid i) (signedDigits β f) (right β g i) (z i) (o i) k := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have current := prefixMinimum (valid := Valid i)
      (e := signedDigits β f) (d := right β g i)
      (zeros := z i) (ones := o i) k (hasCut i)
      (fun l _ a _ => digitAtBound (β+1) (f a + 2^β) l)
      (fun l _ a _ => digitAtBound (β+1) (g (other i a) + 2^β) l)
      (fun l hl => ih l hl (by omega))
    obtain ⟨cells, proof⟩ := ev i k hk
    constructor
    · rw [proof.readZero]
      exact cellsReport current proof 0
    · rw [proof.readOne]
      exact cellsReport current proof 1

theorem scan_half {β : Nat} {f g : Table n} {q : Report n}
    (hf : Bounded β f) (hg : Bounded β g)
    (ev : Certified β f g (zeroFlags q) (oneFlags q)) :
    Convolution (halfTable β f) (halfTable β g) (scan q β) := by
  intro i
  rw [scan_eq]
  have current := prefixMinimum (valid := Valid i)
    (e := signedDigits β f) (d := right β g i)
    (zeros := zeroFlags q i) (ones := oneFlags q i) β (hasCut i)
    (fun l _ a _ => digitAtBound (β+1) (f a + 2^β) l)
    (fun l _ a _ => digitAtBound (β+1) (g (other i a) + 2^β) l)
    (fun l hl => certified_rounds ev i l (by omega))
  simpa only [right, halfTable, fun a => penultimate β f a (hf a),
    fun a => penultimate β (fun u => g (other i u)) a (hg _)] using current

theorem report_last {β : Nat} {f g : Table n} {q : Report n}
    (hf : Bounded β f) (hg : Bounded β g)
    (ev : Certified β f g (zeroFlags q) (oneFlags q)) (i : Index n) :
    ((q β (scan q β) i).1 = true ↔ HasLastTag β f g i (scan q β i) 0) ∧
    ((q β (scan q β) i).2 = true ↔ HasLastTag β f g i (scan q β i) 1) := by
  have spec := certified_rounds ev i β (by omega)
  unfold RoundCorrect Reports winners at spec
  rw [← scan_eq] at spec
  simpa only [right, halfTable, fun a => penultimate β f a (hf a),
    fun a => penultimate β (fun u => g (other i u)) a (hg _),
    lastBit, HasLastTag, zeroFlags, oneFlags, and_assoc] using spec

/-- Any certified reporting procedure specifies the very same RAM input
to the output loop on a bounded instance. -/
theorem prepared_iff_of_certified (s : State) {β : Nat} {f g : Table n} {q : Report n}
    (hf : Bounded β f) (hg : Bounded β g)
    (ev : Certified β f g (zeroFlags q) (oneFlags q)) :
    Prepared s β q ↔ s.halted = false ∧ OutputRoom s n β ∧
      OutputRegisters s n β 0 0 ∧ LastTape s β f g := by
  have minimum := scan_half hf hg ev
  have bits := report_last hf hg ev
  constructor
  · intro h
    refine ⟨h.live, h.room, h.regs, ?_, ?_, ?_⟩
    · simpa only [h.pref] using minimum
    · intro i
      rw [h.pref i]
      exact (flagFor_iff _ (bits i).1).mpr (h.zero i)
    · intro i
      rw [h.pref i]
      exact (flagFor_iff _ (bits i).2).mpr (h.one i)
  · rintro ⟨live, room, regs, tape⟩
    have same := tape.pref.eq_reference.trans minimum.eq_reference.symm
    have pref (i : Index n) : s.mem (recordAddr n i.val) = scan q β i := congrFun same i
    refine ⟨live, room, regs, pref, ?_, ?_⟩
    · intro i
      have bit := tape.zero i
      rw [pref i] at bit
      exact (flagFor_iff _ (bits i).1).mp bit
    · intro i
      have bit := tape.one i
      rw [pref i] at bit
      exact (flagFor_iff _ (bits i).2).mp bit

/-- The same tape works for every plan, including plans that resolve ties
in different cells and process the occurrences in different orders. -/
theorem prepared_iff_lastTape (s : State) (β : Nat) (f g : Table n) (P : Plan n)
    (hf : Bounded β f) (hg : Bounded β g) :
    Prepared s β (report β f g P) ↔ s.halted = false ∧ OutputRoom s n β ∧
      OutputRegisters s n β 0 0 ∧ LastTape s β f g :=
  prepared_iff_of_certified s hf hg (report_certified β f g P)

/-- At width zero both inputs vanish. The shifted values are both one,
so every tag is two and even the two flag words are zero. -/
theorem lastTape_zero {s : State} {f g : Table n}
    (hf : Bounded 0 f) (hg : Bounded 0 g)
    (blank : ∀ i : Index n, ∀ j : Nat, j < 3 → s.mem (recordAddr n i.val + j) = 0) :
    LastTape s 0 f g := by
  have left (i : Index n) : f i = 0 := by
    have h := hf i
    simp only [Int.pow_zero] at h
    omega
  have right (i : Index n) : g i = 0 := by
    have h := hg i
    simp only [Int.pow_zero] at h
    omega
  have base (i : Index n) : s.mem (recordAddr n i.val) = 0 := blank i 0 (by decide)
  constructor
  · intro i
    obtain ⟨a, ha⟩ := hasCut i
    refine ⟨⟨a, ha, ?_⟩, ?_⟩
    · simp [halfTable, left, right, base]
    · intro b _
      simp [halfTable, left, right, base]
  · intro i
    simp [FlagFor, HasLastTag, blank i 1 (by decide), left, right]
  · intro i
    simp [FlagFor, HasLastTag, blank i 2 (by decide), left, right]

theorem initial_lastTape_zero (f g : Table n)
    (hf : Bounded 0 f) (hg : Bounded 0 g) :
    LastTape (initial n 0 f g) 0 f g := by
  apply lastTape_zero hf hg
  intro i j _
  simp only [initial, recordAddr]
  repeat' first | omega | split

end MSSC.RAM
