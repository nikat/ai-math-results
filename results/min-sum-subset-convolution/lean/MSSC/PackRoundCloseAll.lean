import MSSC.PackRoundCloseTrial
import MSSC.PackRoundCloseMinimum

/-! From the certified closing tests of successive stages to the
least bit sum at any output address. Changing the trial weights or
tags between stages leaves the underlying data unchanged. -/
namespace MSSC.Edition2
namespace Rounds
open MSSC.FloorFilter.Packed

variable {C K n r : Nat} {g : DataSet C K} {live done : Nat → Fin C → Bool}
    {cs : Nat → List Lane}

structure Sweep (g : DataSet C K) (n r : Nat) (live done : Nat → Fin C → Bool)
    (cs : Nat → List Lane) : Prop where
  initial : ∀ c, live 0 c = true
  stage : ∀ i < r, Stage g (live i) n (jMax n K) (cs i)
  close : ∀ i < r, ∃ κ N X Y Z,
    Closes g (cs i) (live i) κ N X Y Z ∧
    done i = closed (live i) N X Y Z ∧ live (i+1) = nextLive (live i) N X Y Z

theorem Sweep.history (h : Sweep g n r live done cs) : History r live done := by
  refine ⟨h.initial,?_⟩
  intro i lt
  obtain ⟨_,_,_,_,_,cl,a,b⟩ := h.close i lt
  rw [a,b]
  exact cl.transition (h.stage i lt)

theorem Sweep.pass_iff (h : Sweep g n r live done cs) {i : Nat} (lt : i < r)
    (c : Fin C) (on : done i c = true) (u : Fin K) :
    pass g (cs i) c u ↔ gap g c u = 0 := by
  obtain ⟨_,_,_,_,_,cl,a,_⟩ := h.close i lt
  rw [a] at on
  exact cl.pass_iff (h.stage i lt).good on u

end Rounds

namespace Dense.Trial
open Block Contraction

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p)
    (t : Nat → Trial) (o : Output) (l : Leg) (j : Nat)
    {g : Rounds.DataSet v.cellCount v.cutCount}
    {live done : Nat → v.Place → Bool} {bit : v.Place → v.Part → Nat} {n s R b : Nat}

theorem recover_all (initial : Nat) (k : b ≤ 2) (room : 2^v.t*v.cutCount*v.cellCount < R)
    (bits : ∀ c u, bit c u ≤ 2)
    (sweep : Rounds.Sweep g n s live done (fun i => (t i).cs))
    (enough : v.cellCount < 2^s)
    (fixed : ∀ i < s, data v (t i) = g)
    (gate : ∀ i < s, ∀ c : v.Place, (t i).gate c.val = if done i c then 1 else 0)
    (wt : ∀ i < s, ∀ c u, ((t i).Z (v.T c)).2 *
        (((t i).X (v.A c u)).2 * ((t i).Y (v.B c u)).2) = (R:Int)^(2-bit c u)) :
    Rounds.runningMin initial (fun i => Rounds.decode R (corrected v (t i) o l j)) s ≤ b ↔
      initial ≤ b ∨ ∃ c u, (Rounds.gap g c u = 0 ∧ dest v o l c u = j) ∧ bit c u ≤ b := by
  apply sweep.history.collect (hit:=fun c u => Rounds.gap g c u = 0 ∧ dest v o l c u = j)
    enough initial
  intro i lt
  have ok (c : v.Place) (on : done i c = true) (u : v.Part) :
      Rounds.pass (data v (t i)) (t i).cs c u ↔ Rounds.gap (data v (t i)) c u = 0 := by
    rw [fixed i lt]
    exact sweep.pass_iff lt c on u
  rw [recover_le_iff v (t i) o l j k room bits ok (gate i lt) (wt i lt),fixed i lt]

end Dense.Trial
end MSSC.Edition2
