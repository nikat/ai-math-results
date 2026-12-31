import MSSC.PackPassInput

/-! Each candidate runs the complete corrected cell count. The
normalization scan is charged once per trial. A candidate may use
a different rank at every cell and every filter precision. -/
namespace MSSC.Edition2.Dense.Pass
open Block Contraction FloorFilter FloorFilter.Packed

variable {m d r : Nat} {p : Sheet m d r} {I : Type} {S : Scope I}
    {w : I → Pass p} {T R H : I → Nat} {live : ∀ i, (w i).Flag}

namespace Input
variable (h : Input S w T R)
include h

theorem point {j : I → Nat} (r : Reads S j) :
    Pattern.Input S (fun i => (w i).point (j i)) :=
  ⟨h.pat.z,h.pat.i,h.pat.x,h.pat.y,h.pat.d,h.pat.f,h.pat.b,h.pat.e,
    Rounds.read_tau h.pat.n h.pat.N h.cuts (fun _ => Pass.short _) h.pat.t r,
    h.pat.order,h.pat.B,h.pat.T.le fun _ => Rounds.tau_le ..⟩

theorem candidate {cs : I → Lanes} {j : I → Nat}
    (r : Reads S j) (step : ∀ i, j i ≤ (w i).last)
    (list : Packed.Input S (fun i => (cs i).val))
    (same : ∀ i, Rounds.Uniform (w i).v.n (j i) (cs i).val)
    (on : Read (S.pick (fun i => (w i).v.cellCount))
      (fun i => if live i.1 i.2 then 1 else 0))
    (base : Reads S S.h) (reg : ∀ i, 80 ≤ S.h i)
    (zero : ∀ i k, k < 80 → S.data i k = 0)
    (room : ∀ i, S.h i + R i + (w i).v.cellCount < H i) :
    Scratch S H (fun i => Trial.priceOf ((w i).point (j i))
      ((w i).unitTrial (cs i) .count) (live i)) (fun i => T i+T i) := by
  have addr := base.add h.reserve
  have data := h.unit (cs:=cs) list .count
  have act := h.work (Borrow.self S).toExtends r step data same .cell .z base addr
    reg zero (fun _ => Nat.le_refl _)
  have candidate := Trial.scratch_score (v:=fun i => (w i).point (j i)) (t:=fun i => (w i).unitTrial (cs i) .count)
    (live:=live) (H:=H) (h.point r) h.second h.cells on
    (fun i c _ u => (w i).unit_mass (cs i) (j i) c u) base addr reg zero
    (fun _ => Nat.le_add_right ..) (fun i => Nat.le_of_lt (room i))
    (fun i => by have := room i;omega) act
  exact candidate.mono fun i => Nat.add_le_add_right (h.enough i) _

theorem worker (on : Read (S.pick (fun i => (w i).v.cellCount))
      (fun i => if live i.1 i.2 then 1 else 0))
    (base : Reads S S.h) (reg : ∀ i, 80 ≤ S.h i)
    (zero : ∀ i k, k < 80 → S.data i k = 0)
    (room : ∀ i, S.h i + R i + (w i).v.cellCount < H i) :
    Rounds.Worker S (fun i => (w i).v.n) (fun i => (w i).B) (fun i => (w i).last)
      H (fun i => T i+T i) (fun i => (w i).evaluator (live i)) := by
  intro J D q ctx j u count step a _ _ c
  have localH := h.grow ctx.extendsTo
  have base' : Reads D D.h := (base.view ctx).congr fun i => (ctx.high i).symm
  have flags := on.grow (ctx.borrow.pick _).toExtends
  let b := a.cons c
  let cs : J → Lanes := fun i => ⟨_,b.valid i⟩
  have compat (i : J) : Rounds.Uniform (w (q i)).v.n (j i+1) (cs i).val :=
    ((w (q i)).uniform (live (q i)) (j i)).step _
  exact localH.candidate (cs:=cs) (live:=fun i => live (q i))
    (count.add (.const _ 1)) step b compat flags base'
    (fun i => by rw [ctx.high];exact reg _) (fun i k hk => by rw [ctx.data];exact zero _ _ hk)
    (fun i => by rw [ctx.high];exact room _)

end Input
end MSSC.Edition2.Dense.Pass
