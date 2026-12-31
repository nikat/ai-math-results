import MSSC.GridLeft

/-! The right list is shared by all reads of this ordinary row. -/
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

theorem right_image
    (len : (unitInputs p i l γ loc).ys.length ≤ 2^L)
    (rd : Tables [()] (unitInputs p i l γ loc).ys
      (fun _ => (0,133*2^n)) (partRow loc) H W x a b z st) :
    let G := expand [()] (unitInputs p i l γ loc).ys
      (fun _ => (0,133*2^n)) (partRow loc) a b z st fallback
    Image H W L (AxisK.digits n β q) x st G ∧
      G.items = ((rightRaw p β k f g h i l γ loc).map (bundle onePos 0)).map FuseK.encode := by
  let P := unitInputs p i l γ loc
  let A := fun (u : Unit) E => FuseK.encode (bundle onePos 0 (rhs p β k f g h loc u E))
  have idx (u : Unit) (E : Index n) :
      (index (A u E).1).val = 0+(partRow loc E).1 := by
    rw [Nat.zero_add]
    rfl
  have axes : OnAxes [()] P.ys (fun _ => (0,133*2^n))
      (partRow loc) A β k f g h p.plan.r := fun _ _ E _ => ⟨rfl,E,.inr ⟨rfl,rfl⟩⟩
  have r := image_of_axes [()] P.ys (fun _ => (0,133*2^n)) (partRow loc) A fallback
    prep hk bits sep size (L:=L) (by simpa [P] using len) (fun u _ E _ => idx u E) axes rd
  refine ⟨r.1,?_⟩
  rw [r.2]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,rightRaw,List.map_map]
  rfl

end MSSC.RAM.Flow.GridK
