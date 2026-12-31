import MSSC.GridRun

/-! Every key in an ordinary row can be read from the same two
streams. The streams may be independently permuted by grid expansion. -/
namespace MSSC.RAM.Flow.GridK
open Covering Covering.Bundle Kron FuseK DonorK

variable {n w m : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)
    (loc : Fin (m/1+1) → Fin w → Option (Fin n))
    (P : Inputs (p.stage i).D 1 1 w (m/1+1) m)
    {xs ys : List (Raw 1 m w (m/1+1))}
    (inputs : P = scalar p i l γ loc (leftWeight p) (rightWeight p) m)
    (left : xs.Perm (P.xs.map (P.X (AxisK.X β k f g h p.plan.r))))
    (right : ys.Perm (P.ys.map (P.Y (AxisK.Y β k f g h p.plan.r))))

include inputs left right

theorem scalar_weights :
    (∀ e ∈ xs, suffixWeight e.2.1 = leftWeight p) ∧
    (∀ e ∈ ys, suffixWeight e.2.1 = rightWeight p) := by
  subst P
  constructor
  · intro e he
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (left.mem_iff.mp he)
    exact ((scalar_left ..).mp hx).2.2
  · intro e he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (right.mem_iff.mp he)
    exact ((scalar_right ..).mp hy).2.2

theorem scalar_projection {ls : List (Join.Label n)}
    (whole : p.plan.Whole p.field) (perm : (coords loc).Perm (freeSlots p.field))
    (sub : ls ⊆ p.keys)
    (same : ∀ l' ∈ ls, ∃ γ' : Mask.Addr (p.stage i).D.bits,
      l.2 = l'.2 ∧ ∀ j, p.field j = true →
        pivotBit (p.stage i).D γ l j = pivotBit (p.stage i).D γ' l' j) :
    BankK.Projection (K:=1) xs ys [p] id β k f g h i (fun _ => ls)
      (fun _ _ => emptyWord m) (fun _ l' => pack loc l'.1)
      unitTensor (leftWeight p) (rightWeight p) := by
  constructor
  · intro t ht
    have eq : t = p := List.mem_singleton.mp ht
    subst t
    exact sub
  · intro t ht l' hl'
    have eq : t = p := List.mem_singleton.mp ht
    subst t
    have key : l' ∈ p.plan.cellKeys p.field := (List.mem_filter.mp (sub hl')).1
    obtain ⟨γ',prefixEq,row⟩ := same l' hl'
    have sum := target_weight p l' loc whole perm key
    refine ⟨sum,P,γ',left,right,?_⟩
    rw [inputs,scalar_eq p i l l' γ γ' loc _ _ m prefixEq row]
    apply scalar_realizes p i l' γ' loc _ _ m key (ordinary_of_perm loc perm) sum
    intro y hy
    exact right_weight p loc whole perm y ((mem_rights_js _ _ _ key).mp hy).2.2

end MSSC.RAM.Flow.GridK
