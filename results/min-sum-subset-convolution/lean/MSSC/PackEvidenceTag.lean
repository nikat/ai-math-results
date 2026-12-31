import MSSC.PackEvidenceWitness

/-! The OR over all six role orders is exactly the required bit
test, whether a minimum has one, several or all types of witnesses. -/
namespace MSSC.Edition2.Evidence
open RAM RAM.Flow Covering Mixed Dense Dense.Contraction

variable {g : Nat} (t : Tape g) (r : Roles) (e d b : Nat)

theorem tag_at (c : Cut t.n) (ok : Legal c) :
    let y := roleCut r c
    0 < payload t r b y.2 (other y.1 y.2) y.1 ↔
      Refine.bit t.β t.k t.left c.2 + Refine.bit t.β t.k t.right (other c.1 c.2) = ↑b := by
  dsimp only [payload]
  rw [EmitK.tagPayload_eq t.β t.k t.left t.right r (fun _ => 1) b ok]
  change (0:Int) < (if tags t.β t.left t.right t.k c.1 c.2 = ↑b then 1 else 0) ↔
    tags t.β t.left t.right t.k c.1 c.2 = ↑b
  split <;> omega

theorem found_tag (i : Index t.n) :
    (∃ r ∈ orders, Found t r (slot r i).val (payload t r b)) ↔
    Refine.Tag t.β t.k t.left t.right i (t.m (recordAddr t.n i.val)) ↑b := by
  constructor
  · rintro ⟨rho,_,⟨x,y⟩,⟨ok,_⟩,eq,dst,hit⟩
    obtain ⟨⟨u,a⟩,hu,h⟩ := restore t rho x y ok
    have loc := EmitK.destination_eq rho hu
    have val := slack_at_role t rho _ hu
    have dig := tag_at t rho b _ hu
    dsimp only at loc val dig
    rw [h] at loc val dig
    have addr : u = i := loc.symm.trans ((slot_iff rho y (other x y) x i).mp dst)
    subst addr
    refine ⟨a,hu,?_,dig.mp hit⟩
    rw [← Int.sub_eq_zero,← slack_at,← val]
    exact eq
  · rintro ⟨a,ok,eq,dig⟩
    let c : Cut t.n := (i,a)
    have good : Legal c := ok
    obtain ⟨rho,mem,layer⟩ := ordered_layers c
    let y := roleCut rho c
    refine ⟨rho,mem,y,⟨roleCut_legal ..,layer⟩,?_,?_,(tag_at t rho b c good).mpr dig⟩
    · exact (slack_at_role t rho c good).trans ((slack_at t i a).trans (Int.sub_eq_zero.mpr eq))
    · exact (slot_iff rho y.2 (other y.1 y.2) y.1 i).mpr (EmitK.destination_eq rho good)

end MSSC.Edition2.Evidence
