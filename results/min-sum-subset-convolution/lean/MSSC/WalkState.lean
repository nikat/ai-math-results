import MSSC.WalkMark
import MSSC.WalkTernary
import MSSC.FlowScalePass

/-! State of a descending traversal of the ternary cuts. At counter
r, the processed codes form the half-open interval [r, 3^n). -/
namespace MSSC.RAM.Flow.Walk
open Refine Scale

variable {n β k r W : Nat} {f g : Table n} {m t : Mem}

def slot (i : Index n) (b : Nat) := recordAddr n i.val+1+b

structure Ready (β k : Nat) (f g : Table n) (m : Mem) : Prop extends Scaled β k f g m where
  z : m 2 = 0
  o : m 3 = 1
  lf : m 4 = ↑(start n)
  rg : m 5 = ↑(start n+2^n : Nat)
  dest : m 6 = ↑(recordAddr n 0)
  stride : m 7 = 3

def Seen (β k : Nat) (f g : Table n) (m : Mem) (r : Nat) (i : Index n) (b : Nat) :=
  ∃ q, r ≤ q ∧ q < 3^n ∧ (cut n q).1 = i ∧ delta β k f g m i (cut n q).2 = b

def FlagsOk (β k : Nat) (f g : Table n) (m : Mem) (r : Nat) :=
  ∀ i : Index n, ∀ b : Nat, b ≤ 1 →
    IsDigit (m (slot i b)) ∧ (0 < m (slot i b) ↔ Seen β k f g m r i b)

def Safe (n j : Nat) := j < 10 ∨ (∃ i : Index n, j = recordAddr n i.val) ∨ Pack.base n ≤ j

theorem Ready.frame (h : Ready β k f g m) (same : ∀ j, Safe n j → t j = m j) :
    Ready β k f g t := by
  have reg (j : Nat) (hj : j < 10) := same j (.inl hj)
  have far (j : Nat) (hj : Pack.base n ≤ j) := same j (.inr (.inr hj))
  have curr : Current β k f g t := by
    refine ⟨h.arrays.frame ?_,(reg 8 (by decide)).trans h.left,
      (reg 9 (by decide)).trans h.level,?_⟩
    · intro j hj
      rcases hj with hj|hj
      · exact reg j (by omega)
      · exact far j hj.1
    · intro i
      change MinimumOn _ _ (t (recordAddr n i.val))
      rw [same _ (.inr (.inl ⟨i,rfl⟩))]
      exact h.minima i
  exact ⟨⟨curr,fun i => (far _ (by unfold start; omega)).trans (h.lword i),
    fun i => (far _ (by unfold start; omega)).trans (h.rword i)⟩,
    (reg _ (by decide)).trans h.z,(reg _ (by decide)).trans h.o,
    (reg _ (by decide)).trans h.lf,(reg _ (by decide)).trans h.rg,
    (reg _ (by decide)).trans h.dest,(reg _ (by decide)).trans h.stride⟩

theorem FlagsOk.empty (zero : ∀ i : Index n, m (recordAddr n i.val+1) = 0 ∧
    m (recordAddr n i.val+2) = 0) : FlagsOk β k f g m (3^n) := by
  intro i b hb
  have v : m (slot i b) = 0 := by
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · exact (zero i).1
    · exact (zero i).2
  rw [v]
  exact ⟨by unfold IsDigit; decide,fun h => by omega,fun ⟨q,lo,hi,_⟩ => by omega⟩

theorem seen_all (cur : Scaled β k f g m) (i : Index n) (b : Nat) (hb : b ≤ 1) :
    Seen β k f g m 0 i b ↔ Tag β k f g i (m (recordAddr n i.val)) b := by
  constructor
  · rintro ⟨q,_,_,rfl,hit⟩
    exact ⟨_,cut_valid n q,(delta_eq_tag cur (cut_valid n q) (by omega)).mp hit⟩
  · rintro ⟨a,ha,best,tag⟩
    obtain ⟨q,hq,eq⟩ := cut_surj i a ha
    refine ⟨q,Nat.zero_le _,hq,by rw [eq],?_⟩
    rw [eq]
    exact (delta_eq_tag cur ha (by omega)).mpr ⟨best,tag⟩

theorem FlagsOk.counts (h : FlagsOk β k f g m 0) (cur : Scaled β k f g m)
    (bits : 2 ≤ W) : Counts W β k f g m := by
  have fit (x : Int) (d : IsDigit x) : Data W x := by
    unfold IsDigit at d
    rcases (show x = 0 ∨ x = 1 by omega) with rfl|rfl <;> exact bits
  refine ⟨cur.toCurrent,?_,?_,?_,?_⟩
  · exact fun i => (h i 0 (by decide)).2.trans (seen_all cur i 0 (by decide))
  · exact fun i => (h i 1 (by decide)).2.trans (seen_all cur i 1 (by decide))
  · exact fun i => ⟨(h i 0 (by decide)).1.1,(h i 1 (by decide)).1.1⟩
  · exact fun i => ⟨fit _ (h i 0 (by decide)).1,fit _ (h i 1 (by decide)).1⟩

end MSSC.RAM.Flow.Walk
