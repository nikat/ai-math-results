import MSSC.MosaicCode

/-! The two left offset tapes combine a packed tensor row and a disjoint
pair of masks into the row index and input address of a mixed record. -/
namespace MSSC.RAM.Flow.MosaicK.Code
open Covering GridK Kron FuseK DonorK

variable {n t m u v b w K : Nat} (C : Code n t m u v b w (m/K+1))
    (hk : 0 < K) (a₀ : Fin (u*v))

def leftOffsets : Head n t → Nat × Nat :=
  leftOf hk a₀ w C.tag (fun a => 132*2^n+a.2.val)

def tailOffsets : Index n → Nat × Nat :=
  rightOf hk a₀ C.first (pack C.loc) (fun E => E.val)

theorem mixed_address {a : Head n t} {E : Index n}
    (ha : a ∈ C.parts.heads) (he : E ∈ C.parts.tails) :
    (C.leftOffsets hk a₀ a).2+(C.tailOffsets hk a₀ E).2 =
      132*2^n+(C.parts.put a E).2.val := by
  change 132*2^n+a.2.val+E.val =
    132*2^n+(joinMask C.parts.field (bitsOf a.2) E).val
  rw [joinMask_val,C.parts.inner E he,Nat.add_assoc]
  change _ = 132*2^n+((outerMask C.parts.field a.2).val+E.val)
  rw [C.parts.outer a ha]

variable {a c z x H W L β k q : Nat} {st : Mem} {f g h : Table n} {ρ : Roles}

theorem left_image (prep : AxisK.Prepared β k q f g h ρ st) (level : k ≤ β)
    (bits : AxisK.digits n β q+4 ≤ W) (sep : 135*2^n ≤ x)
    (size : Data W ↑(((u*v)^K*2^w)^(m/K+1) : Nat))
    (fallback : Word ((u*v)^K*2^w) (m/K+1))
    (len : C.parts.heads.length*C.parts.tails.length ≤ 2^L)
    (rd : Tables C.parts.heads C.parts.tails (C.leftOffsets hk a₀)
      (C.tailOffsets hk a₀) H W x a c z st) :
    let G := expand C.parts.heads C.parts.tails (C.leftOffsets hk a₀)
      (C.tailOffsets hk a₀) a c z st fallback
    Image H W L (AxisK.digits n β q) x st G ∧
      G.items = ((C.rawX (AxisK.X β k f g h ρ)).map (bundle hk a₀)).map FuseK.encode := by
  let A := fun i E => FuseK.encode (bundle hk a₀ (C.entry (AxisK.X β k f g h ρ) i E))
  have idx (i : Head n t) (E : Index n) :
      (index (A i E).1).val = (C.leftOffsets hk a₀ i).1+(C.tailOffsets hk a₀ E).1 :=
    separated hk a₀ C.tag C.first (pack C.loc)
      (fun j F => AxisK.X β k f g h ρ (C.parts.put j F).2)
      (fun j => 132*2^n+j.2.val) (fun F => F.val) i E
  have axes : OnAxes C.parts.heads C.parts.tails (C.leftOffsets hk a₀)
      (C.tailOffsets hk a₀) A β k f g h ρ := by
    intro i hi E he
    exact ⟨rfl,(C.parts.put i E).2,.inl ⟨C.mixed_address hk a₀ hi he,rfl⟩⟩
  have r := image_of_axes _ _ _ _ A fallback prep level bits sep size len
    (fun i _ E _ => idx i E) axes rd
  refine ⟨r.1,?_⟩
  rw [r.2]
  simp only [rawX,List.map_flatMap,List.map_map]
  rfl

end MSSC.RAM.Flow.MosaicK.Code
