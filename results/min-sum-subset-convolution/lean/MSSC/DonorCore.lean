import MSSC.DonorMemory
import MSSC.DonorWires
import MSSC.DonorWeight
import MSSC.DonorReuse
import MSSC.KronTrivial

/-! The rank-one scalar program evaluates all the keys in one
ordinary row at once, with explicit stream length bounds. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Bundle Mixed ExactFilter

variable {n : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)
open Kron FuseK RingK FoldK

def unitPlan := trivialPlan unitTensor

theorem onePos : 0 < (1 : Nat) := by decide

variable {w m u L E H W M v x y₁ y₂ j e : Nat} {st : Mem}
    (loc : Fin (m/1+1) → Fin w → Option (Fin n))
    (P : Inputs (p.stage i).D 1 1 w (m/1+1) m)

theorem scalar_memory (whole : p.plan.Whole p.field)
    (perm : (coords loc).Perm (freeSlots p.field))
    (inputs : P = scalar p i l γ loc (leftWeight p) (rightWeight p) m)
    (base : st 49 = x) (power : st 29 = ↑(m/1+1 : Nat)) (len : st 46 = V)
    (start : 80 ≤ x) (last : Addr H W (origin x u V+8*needed unitPlan w m V))
    (pos : 0 < V) (digit : 0 < u)
    (left : HistK.Source st H W y₁ 4 5 M v (P.leftStream onePos 0 (AxisK.X β k f g h p.plan.r)))
    (right : HistK.Source st H W y₂ 6 7 M v (P.rightStream onePos 0 (AxisK.Y β k f g h p.plan.r)))
    (sx : y₁+3*P.xs.length ≤ x ∨ origin x u V+8*needed unitPlan w m V ≤ y₁)
    (sy : y₂+3*P.ys.length ≤ x ∨ origin x u V+8*needed unitPlan w m V ≤ y₂)
    (size : m < L) (he : E ≤ L) (limit : V ≤ (L+β+2)^j * 2^E)
    (input : M+v ≤ (L+β+2)^e)
    (bits : (L+β+2)^groupWidthDegree (combined w (factors unitPlan)).widthConstant j u e ≤ W) :
    ∃ t steps, Eval H W (HistK.command u (combined w (factors unitPlan))) st t steps ∧
      (∀ l' ∈ p.plan.cellKeys p.field, ∀ γ' : Mask.Addr (p.stage i).D.bits,
        l.2 = l'.2 → (∀ j, p.field j = true →
          pivotBit (p.stage i).D γ l j = pivotBit (p.stage i).D γ' l' j) →
        t (answerAddr unitPlan x u onePos 0 pos (emptyWord m) (pack loc l'.1)
          (AxisK.Z β k f g h p.plan.r l'.1)) = ↑(denseCount p β k f g h i V l')) ∧
      HistK.Source t H W y₁ 4 5 M v (P.leftStream onePos 0 (AxisK.X β k f g h p.plan.r)) ∧
      HistK.Source t H W y₂ 6 7 M v (P.rightStream onePos 0 (AxisK.Y β k f g h p.plan.r)) ∧
      (∀ j, sizeSafe j → j < x ∨ origin x u V+8*needed unitPlan w m V ≤ j → t j = st j) ∧
      steps + 8*(needed unitPlan w m V + block u V) ≤
        (L+β+2)^degree 1 1 1 1 w j u * (2^(E+L/u) * 2^(w*(m+1))) +
          18*(2^(p.maps i).bits * Quota.ways (freeSlots p.field).length (leftWeight p) +
            Quota.ways (freeSlots p.field).length (rightWeight p)) := by
  have ok := trivialPlan_correct unitTensor
  have fit : unitPlan.length ≤ 1^1 := Kron.budget _ (by decide)
  have hx : ∀ x ∈ P.xs, suffixWeight (P.U x) = leftWeight p := by
    rw [inputs]
    intro x hx
    exact ((scalar_left ..).mp hx).2.2
  have hy : ∀ y ∈ P.ys, suffixWeight (P.W y) = rightWeight p := by
    rw [inputs]
    intro y hy
    exact ((scalar_right ..).mp hy).2.2
  obtain ⟨t,steps,ev,out,keep₁,keep₂,frame,cost⟩ :=
    memory_eval p β k f g h i V P onePos (show unitTensor 0 0 0 = 1 from rfl) ok hx hy
      base power len start last onePos (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
      fit pos digit left right sx sy size he limit input bits
  have all := ordinary_of_perm loc perm
  refine ⟨t,steps,ev,?_,keep₁,keep₂,frame,?_⟩
  · intro l' hl' γ' right row
    have sum := target_weight p l' loc whole perm hl'
    apply out l' hl' γ' _ _ sum
    rw [inputs,scalar_eq p i l l' γ γ' loc _ _ m right row]
    apply scalar_realizes p i l' γ' loc _ _ m hl' all sum
    intro y hy
    exact right_weight p loc whole perm y ((mem_rights_js _ _ _ hl').mp hy).2.2
  · refine Nat.le_trans cost ?_
    rw [inputs]
    obtain ⟨lt,rt⟩ := scalar_layer_lengths p i l γ loc (leftWeight p) (rightWeight p) m
      all (perm.symm.nodup (List.filter_sublist.nodup (List.nodup_finRange _)))
    refine Nat.add_le_add ?_ (Nat.mul_le_mul_left _ (Nat.add_le_add lt rt))
    simp only [trivialPlan_length,Nat.one_pow,Nat.one_mul,Nat.div_one,Nat.le_refl]

end MSSC.RAM.Flow.DonorK
