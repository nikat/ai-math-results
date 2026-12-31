import MSSC.MosaicLayout

/-! Every genuine translated pair occurs in the two input lists.
Recover the row from the address and use complementation to check
the left quotas without a search through possible partners. -/
namespace MSSC.RAM.Flow.MosaicK
open Covering Covering.Bundle GridK Kron FuseK DonorK

variable {n m t u v b c s r d w : Nat}

variable {K L β k q H W V i a x y z : Nat} {f g h : Table n} {ρ : Roles} {st : Mem}

variable (p : Part n) (i : Nat) (C : Code n (p.stage i).D.bits m u v b w d)
    (T : LocalTensor (u*v) b c s r) (slot : Fin m → Fin s → Fin n)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits) (z : Word c m)

variable (J : Index n) (pool : List (Index n)) (tag : Index n → Fin m → Nat)
    (guard : Index n → Prop) (A B : Nat) (tail : Fin m → Nat)

variable (geo : Geometry p i C slot) (rows : Rows p i C T J pool tag guard)
    (out : Output p i C T slot l γ z J pool tag A B)
    (alpha : Alphabet p i C T slot z)
    (layers : Layers p i C T slot l z guard A B tail)

theorem pack_inner (E : Index n) :
    pack C.loc (innerMask C.parts.field E) = pack C.loc E := by
  funext a
  unfold DonorK.pack
  apply congrArg Kron.index
  funext k
  cases hh : C.loc a k with
  | none => rfl
  | some j => simp [innerMask_bit,C.off a k j hh]

include geo rows out layers in
theorem covers {x : Source (p.stage i).D} {y : Index n} (hit : Matches p i l γ x y) :
    x ∈ C.parts.left ∧ y ∈ C.parts.right := by
  have hy := (layers.membership y hit.2.2.1).mpr hit.2.1
  obtain ⟨ok,counts⟩ := (layers.donor x.2).mp hit.1
  have eq := (recovered C.parts.field (p.stage i).D J γ l x out.jbits).mpr
    (fun j hj => hit.2.2.2.1 j (geo.outer j hj))
  refine ⟨(C.parts.mem_left x).mpr ⟨(rows.exact _).mpr
    ⟨outer_idem ..,ok,eq.symm ▸ out.mem⟩,(layers.tailBits _).mpr
      ⟨innerMask_idem ..,?_,?_⟩⟩,hy⟩
  · have weight := (C.match_disjoint geo.off hit).weight
    rw [out.size,layers.rightSize y hy] at weight
    rw [pack_inner p i C]
    omega
  · intro j
    have full := count_full p i slot l γ j hit (out.full j)
    rw [layers.quota y hit.2.1 j] at full
    rw [count_inner p i C slot j x.2 (geo.localOff j),count_add p slot j,counts j]
    omega

end MSSC.RAM.Flow.MosaicK
