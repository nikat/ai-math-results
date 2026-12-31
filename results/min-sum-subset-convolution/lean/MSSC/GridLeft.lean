import MSSC.GridScalar

/-! The ordinary left offset tape contains one pair per valid address
and one per suffix. It stores no signed values. -/
namespace MSSC.RAM.Flow.GridK
open Covering Covering.Bundle Kron FuseK DonorK

variable {n w m : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)
    (loc : Fin (m/1+1) → Fin w → Option (Fin n))
variable {a b z x H W L q : Nat} {st : Mem}

variable (prep : AxisK.Prepared β k q f g h p.plan.r st)
    (hk : k ≤ β) (bits : AxisK.digits n β q+4 ≤ W) (sep : 135*2^n ≤ x)
    (size : Data W ↑((1^1 * 2^w)^(m/1+1) : Nat))
    (fallback : Word (1^1*2^w) (m/1+1))

include prep hk bits sep size

theorem left_image
    (len : (prefixList p i l γ).length*(suffixes p loc).length ≤ 2^L)
    (rd : Tables (prefixList p i l γ) (suffixes p loc)
      (partBase p i l γ) (partRow loc) H W x a b z st) :
    let G := expand (prefixList p i l γ) (suffixes p loc)
      (partBase p i l γ) (partRow loc) a b z st fallback
    Image H W L (AxisK.digits n β q) x st G ∧
      G.items = ((leftRaw p β k f g h i l γ loc).map (bundle onePos 0)).map FuseK.encode := by
  let A := fun u E => FuseK.encode (bundle onePos 0 (lhs p β k f g h i l γ loc u E))
  have idx (u : Mask.Addr (p.stage i).D.bits) (E : Index n) :
      (index (A u E).1).val = (partBase p i l γ u).1+(partRow loc E).1 := by
    rw [partBase,Nat.zero_add]
    rfl
  have axes : OnAxes (prefixList p i l γ) (suffixes p loc) (partBase p i l γ)
      (partRow loc) A β k f g h p.plan.r := by
    intro u _ E he
    have maskEq := ((mem_suffixList p.field loc (leftWeight p) E).mp he).1
    refine ⟨rfl,joinMask p.field (pivotBit (p.stage i).D (Mask.translate γ u) l) E,.inl ⟨?_,rfl⟩⟩
    rw [joinMask_val,maskEq,← Nat.add_assoc]
    rfl
  have r := image_of_axes _ _ _ _ A fallback prep hk bits sep size len (fun u _ E _ =>
    idx u E) axes rd
  refine ⟨r.1,?_⟩
  rw [r.2]
  simp only [leftRaw,List.map_flatMap,List.map_map]
  rfl

end MSSC.RAM.Flow.GridK
