import MSSC.GridCore

/-! The right stream needs one fixed axis base and one tensor row
offset per label. Repeated labels retain their full multiplicity. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering GridK Kron FuseK DonorK

variable {n b m K w d : Nat}

def rawY (ys : List (Index n)) (B : Index n → Word b m)
    (loc : Fin d → Fin w → Option (Fin n)) (Y : Table n) : List (Raw b m w d) :=
  ys.map fun E => (B E,pack loc E,Y E,1)

def rightOffsets (hk : 0 < K) (b₀ : Fin b) (B : Index n → Word b m)
    (loc : Fin (m/K+1) → Fin w → Option (Fin n)) (E : Index n) : Nat × Nat :=
  ((index (paired (packWord hk b₀ (B E)) (pack loc E))).val,E.val)

variable {a c z x H W L β k q : Nat} {st : Mem} {f g h : Table n} {ρ : Roles}

theorem right_image (ys : List (Index n)) (B : Index n → Word b m)
    (loc : Fin (m/K+1) → Fin w → Option (Fin n)) (hk : 0 < K) (b₀ : Fin b)
    (prep : AxisK.Prepared β k q f g h ρ st) (level : k ≤ β)
    (bits : AxisK.digits n β q+4 ≤ W) (sep : 135*2^n ≤ x)
    (size : Data W ↑((b^K*2^w)^(m/K+1) : Nat))
    (fallback : Word (b^K*2^w) (m/K+1)) (len : ys.length ≤ 2^L)
    (rd : Tables [()] ys (fun _ => (0,133*2^n)) (rightOffsets hk b₀ B loc) H W x a c z st) :
    let G := expand [()] ys (fun _ => (0,133*2^n)) (rightOffsets hk b₀ B loc) a c z st fallback
    Image H W L (AxisK.digits n β q) x st G ∧
      G.items = ((rawY ys B loc (AxisK.Y β k f g h ρ)).map (bundle hk b₀)).map FuseK.encode := by
  let A := fun (_ : Unit) (E : Index n) =>
    FuseK.encode (bundle hk b₀ (B E,pack loc E,AxisK.Y β k f g h ρ E,1))
  have idx (u : Unit) (E : Index n) :
      (index (A u E).1).val = 0+(rightOffsets hk b₀ B loc E).1 := by
    rw [Nat.zero_add]
    rfl
  have axes : OnAxes [()] ys (fun _ => (0,133*2^n))
      (rightOffsets hk b₀ B loc) A β k f g h ρ := fun _ _ E _ => ⟨rfl,E,.inr ⟨rfl,rfl⟩⟩
  have r := image_of_axes [()] ys (fun _ => (0,133*2^n)) (rightOffsets hk b₀ B loc) A
    fallback prep level bits sep size (L:=L) (by simpa using len) (fun u _ E _ => idx u E) axes rd
  refine ⟨r.1,?_⟩
  rw [r.2]
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,rawY,List.map_map]
  rfl

end MSSC.RAM.Flow.MosaicK
