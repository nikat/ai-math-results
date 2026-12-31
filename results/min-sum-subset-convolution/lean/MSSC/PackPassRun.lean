import MSSC.PackPassExecute

/-! A complete order. Its increment is nonnegative at every output
mask. Positivity characterizes a genuine tight cut of positive
weight, even when several cells contribute at one mask. -/
namespace MSSC.Edition2.Dense.Pass
open MSSC.Edition2.Dense MSSC.Edition2.Dense.Contraction

private theorem result_iff {m d r : Nat} {p : Block.Sheet m d r} (w : Dense.Pass p)
    (l : Leg) (j : Nat) :
    0 ≤ w.result l j ∧ (0 < w.result l j ↔
      ∃ a : w.v.Place, ∃ u : w.v.Part,
        Evidence.gap w.X w.Y w.Z (w.v.A a u) (w.v.B a u) (w.v.T a) = 0 ∧
        Evidence.output l (w.v.A a u) (w.v.B a u) (w.v.T a) = j ∧
        0 < Evidence.weight w.X w.Y w.Z (w.v.A a u) (w.v.B a u) (w.v.T a)) := by
  cases l <;> exact w.positive_result _ j

theorem run {m d r : Nat} {p : Block.Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Dense.Pass p} {P R n dest : I → Nat}
    (input : Input S w (fun i => 3*P i) R)
    (l : Leg) (len : ∀ i, (w i).v.n = n i)
    (room : ∀ i, S.h i + need (R i) (cells w i) ≤ dest i) :
    ∃ f, Increment S dest (fun i => 2^n i)
      (fun i => (P i+1)*2^(2*Rounds.h (n i))) f ∧
      ∀ i j, 0 ≤ f i j ∧ (0 < f i j ↔
        let a := (w i).v
        ∃ c : a.Place, ∃ u : a.Part,
          Evidence.gap (w i).X (w i).Y (w i).Z (a.A c u) (a.B c u) (a.T c) = 0 ∧
          Evidence.output l (a.A c u) (a.B c u) (a.T c) = j ∧
          0 < Evidence.weight (w i).X (w i).Y (w i).Z (a.A c u) (a.B c u) (a.T c)) := by
  have call := input.execute (P:=P) (dest:=dest) l (fun _ => Nat.le_refl _) room
  simp only [len] at call
  exact ⟨fun i => (w i).result l,call,fun i => result_iff (w i) l⟩

end MSSC.Edition2.Dense.Pass
