import MSSC.LinkCounts
import MSSC.TagCounts

/-! The arithmetic core has an ordinary instruction bound and a cell bound.
The linker handles program placement, the entry state, all extra steps and
the conversion to the original phase accounting of Producer. -/
namespace MSSC.RAM
open Mixed Cells
variable {n β : Nat} {f g : Table n}

/-- The actual list algorithm supplies valid, potentially non-Boolean
counts on any legal complete cover, even with repeated occurrences.
This lemma is about values. Writing them efficiently remains separate. -/
theorem countTape_of_greedy {s : State} (cover : Cover (@Legal n))
    (hf : Bounded β f) (hg : Bounded β g)
    (pref : ∀ i : Index n, s.mem (recordAddr n i.val) =
      scan (Greedy.reportOnly β f g cover) β i)
    (counts : ∀ i : Index n, ∀ b : Nat, b < 2 →
      s.mem (recordAddr n i.val + 1 + b) =
        greedyTagCount β f g cover (scan (Greedy.reportOnly β f g cover) β) i b) :
    CountTape s β f g := by
  have ok := greedyTagCount_spec β f g cover hf hg
  constructor
  · simpa only [pref] using scan_half hf hg (Greedy.certified β f g cover)
  · intro i
    rw [pref, counts i 0 (by decide)]
    exact (ok i).1
  · intro i
    rw [pref, counts i 1 (by decide)]
    exact (ok i).2

/-- A single stand-alone program, run on the original inputs. No phase
list, report, cover, prepared registers or initial space reserve is assumed.
It exits live at its boundary with the header and the three numerical slots. -/
def CountCore : Prop :=
  ∃ (core : Program) (d w : Nat) (e : Nat → Nat),
    Schedule.Sublinear e ∧
    ∀ (n β : Nat) (f g : Table n), Bounded β f → Bounded β g →
    ∃ k : Nat, let s := run core (initial n β f g) k
               AtCounts core β f g k ∧ s.width ≤ (n+β+2)^w ∧
               k ≤ (n+β+2)^d * 2^(1484513816*n/1000000000 + e n) ∧
               s.high ≤ (n+β+2)^d * 2^(1371616630*n/1000000000 + e n)

/-- One common polynomial absorbs the setup, normalization and spare cell. -/
private theorem extra_budget {d a b k m : Nat} (n β : Nat) (ha : n ≤ a) (hb : n ≤ b)
    (time : k ≤ (n+β+2)^d * 2^a) (cells : m ≤ (n+β+2)^d * 2^b) :
    k + closeSteps n β ≤ (n+β+2)^(d+8) * 2^a ∧
    max m (reserveEnd n+1) ≤ (n+β+2)^(d+8) * 2^b := by
  let P := n+β+2
  have p2 : 2 ≤ P := by unfold P; omega
  have dp : 1 ≤ P^d := Nat.pow_pos (by omega)
  have pow : 1 ≤ 2^n := Nat.pow_pos (by decide)
  have pad : 128 ≤ P^7 := Nat.pow_le_pow_left p2 7
  have extra (t : Nat) (ht : n ≤ t) :
      P^d * 2^t + 100 * (P * 2^n) ≤ P^(d+8) * 2^t := by
    have under : 2^n ≤ P^d * 2^t := by
      have z := Nat.mul_le_mul dp (Nat.pow_le_pow_right (by decide : 0<2) ht)
      rwa [Nat.one_mul] at z
    have le := Nat.mul_le_mul_left P under
    have one := Nat.mul_le_mul_right (P^d * 2^t) p2
    have room := Nat.mul_le_mul_right (P * (P^d * 2^t)) pad
    have rearrange : P^(d+8) * 2^t = P^7 * (P * (P^d * 2^t)) := by
      rw [Nat.pow_add, Nat.pow_succ P 7]; ac_rfl
    rw [rearrange]
    omega
  have mul1 := Nat.mul_le_mul_left P pow
  have mul2 := Nat.mul_le_mul_right (2^n) p2
  have small : closeSteps n β ≤ 100*(P*2^n) := by
    rw [closeSteps_eq]; unfold P at *; omega
  have ram : reserveEnd n + 1 ≤ 100*(P*2^n) := by unfold reserveEnd; omega
  exact ⟨Nat.le_trans (Nat.add_le_add time small) (extra a ha),
    Nat.le_trans (Nat.max_le.mpr ⟨Nat.le_trans cells (Nat.le_add_right _ _),
      Nat.le_trans ram (Nat.le_add_left _ _)⟩) (extra b hb)⟩

theorem producer_of_countCore (h : CountCore) : Producer := by
  obtain ⟨core,d,w,e,he,works⟩ := h
  refine ⟨withCounts core,d+8,0,w,e,fun _ => 0,he,Schedule.constSublinear 0,?_⟩
  intro n β f g hf hg
  obtain ⟨k,ready,width,time,mem⟩ := works n β f g hf hg
  obtain ⟨pc,high,word,_,prepared⟩ := ready.close hf hg
  obtain ⟨ts,ms⟩ := extra_budget n β (by omega) (by omega) time mem
  let steps := k + closeSteps n β
  let t := run (linked core) (initial n β f g) steps
  let P := simple β f g []
  refine ⟨steps,P,[(steps,t.high)],pc,prepared P,Nat.le_trans (Nat.le_of_eq word) width,?_⟩
  change Schedule.Accounts n β (d+8) 0 (e n) 0 steps t.high [(steps,t.high)]
  refine ⟨by simp, List.le_max_of_mem (by simp), by simp, ?_⟩
  intro z hz
  obtain rfl := List.mem_singleton.mp hz
  exact ⟨ts, Nat.le_trans (Nat.le_of_eq high) ms⟩

theorem backend_of_countCore (h : CountCore) : MixedBackend :=
  backend_of_producer (producer_of_countCore h)

theorem main_of_countCore (h : CountCore) : MainClaim :=
  main_of_producer (producer_of_countCore h)

end MSSC.RAM
