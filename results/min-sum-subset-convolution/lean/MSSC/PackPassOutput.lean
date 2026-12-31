import MSSC.PackPassRun

/-! Expose the actual masks and numerical feeds, independently of
the representation chosen for the internal pass. -/
namespace MSSC.Edition2.Dense.Pass
open Block Contraction

theorem output {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Dense.Pass p} {P R n dest C : I → Nat}
    (input : Input S w (fun i => 3*P i) R)
    (l : Leg) (len : ∀ i, (w i).v.n = n i)
    (room : ∀ i, S.h i + C i ≤ dest i)
    (v : I → Pattern p) (X Y Z : I → Parcel.Feed)
    (space : ∀ i, need (R i) (v i).cellCount ≤ C i)
    (va : ∀ i, (w i).v = v i)
    (xa : ∀ i, (w i).X = X i) (ya : ∀ i, (w i).Y = Y i) (za : ∀ i, (w i).Z = Z i) :
    ∃ f, Increment S dest (fun i => 2^n i)
      (fun i => (P i+1)*2^(2*Rounds.h (n i))) f ∧
      ∀ i j, 0 ≤ f i j ∧ (0 < f i j ↔
        let a := v i
        ∃ c : a.Place, ∃ u : a.Part,
          Evidence.gap (X i) (Y i) (Z i) (a.A c u) (a.B c u) (a.T c) = 0 ∧
          Evidence.output l (a.A c u) (a.B c u) (a.T c) = j ∧
          0 < Evidence.weight (X i) (Y i) (Z i) (a.A c u) (a.B c u) (a.T c)) := by
  have spare (i : I) : S.h i + need (R i) (cells w i) ≤ dest i := by
    unfold cells
    rw [va]
    exact Nat.le_trans (Nat.add_le_add_left (space i) _) (room i)
  obtain ⟨f,cmd,ok⟩ := run input l len spare
  refine ⟨f,cmd,?_⟩
  intro i j
  rw [← va,← xa,← ya,← za]
  exact ok i j

end MSSC.Edition2.Dense.Pass
