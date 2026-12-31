import MSSC.PackRoundCloseBits
import MSSC.PackCorrected

/-! Specialize the closing test and threshold decoder to corrected
tensor trials. The destination may be any of the three free roles. -/
namespace MSSC.Edition2.Dense.Trial
open Block Contraction

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p) (t : Trial)

theorem corrected_weighted (c : v.Place) (f : v.Part → Int)
    (eq : ∀ u, mass v t c u = f u) :
    corrected v t .cell .z c.val = Rounds.weightedSum (data v t) t.cs v.multiplicity c f := by
  rw [by_cell,Rounds.weighted_terms]
  exact total_congr fun u => by rw [eq]

theorem corrected_X (c : v.Place)
    (eq : ∀ u, mass v t c u = (t.X (v.A c u)).1) :
    corrected v t .cell .z c.val = Rounds.sumX (data v t) t.cs v.multiplicity c :=
  corrected_weighted v t c _ eq

theorem corrected_Y (c : v.Place)
    (eq : ∀ u, mass v t c u = (t.Y (v.B c u)).1) :
    corrected v t .cell .z c.val = Rounds.sumY (data v t) t.cs v.multiplicity c :=
  corrected_weighted v t c _ eq

/-- Only the product of the three numerical weights matters. In
particular, a bit may belong to the coordinate left free by the bank. -/
theorem recover_le_iff (o : Output) (l : Leg) (j : Nat)
    {done : v.Place → Bool} {bit : v.Place → v.Part → Nat} {R b : Nat}
    (k : b ≤ 2) (room : 2^v.t*v.cutCount*v.cellCount < R)
    (bits : ∀ c u, bit c u ≤ 2)
    (good : ∀ c, done c = true → ∀ u,
      Rounds.pass (data v t) t.cs c u ↔ Rounds.gap (data v t) c u = 0)
    (gate : ∀ c : v.Place, t.gate c.val = if done c then 1 else 0)
    (wt : ∀ c u, (t.Z (v.T c)).2 * ((t.X (v.A c u)).2 * (t.Y (v.B c u)).2) =
      (R:Int)^(2-bit c u)) :
    Rounds.decode R (corrected v t o l j) ≤ b ↔ ∃ c u,
      (done c = true ∧ Rounds.gap (data v t) c u = 0 ∧ dest v o l c u = j) ∧ bit c u ≤ b := by
  unfold corrected
  apply Rounds.decode_le_iff (κ:=v.multiplicity) (bit:=bit)
    (hit:=fun c u => done c = true ∧ Rounds.gap (data v t) c u = 0 ∧ dest v o l c u = j)
    k room v.multiplicity_pos v.multiplicity_le bits
  · rintro c u ⟨on,z,eq⟩
    rw [ite_eq_left ⟨(good c on u).mpr z,eq⟩,mass,gate,ite_eq_left on,Int.mul_one,wt]
  · intro c u off
    by_cases on : done c = true
    · exact ite_eq_right fun h => off ⟨on,(good c on u).mp h.1,h.2⟩
    · simp [mass,gate,on]

end MSSC.Edition2.Dense.Trial
