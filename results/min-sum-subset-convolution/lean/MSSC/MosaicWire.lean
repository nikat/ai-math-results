import MSSC.MosaicCover

/-! A row is recognized by undoing the outer shift. Local letters
see the untouched block bits even when different addresses select
the same local mask. -/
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

include geo alpha out in
theorem letters :
    Letters p i l γ (C.inputs (p.stage i).D) T z slot := by
  refine ⟨?_,alpha.second,out.field,out.second,out.pivot,?_,out.full⟩
  · intro x hx j k
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hx
    obtain ⟨E,hE,rfl⟩ := List.mem_map.mp mem
    change (T.A (C.letters _ j)).first k = _
    rw [C.letters_put ha hE,alpha.first _ ha _ hE,Parts.put,joinMask_bit,geo.localOff]
    rfl
  · intro x hx j k hfield
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hx
    obtain ⟨E,hE,rfl⟩ := List.mem_map.mp mem
    change (T.A (C.letters _ j)).mask _ k = _
    rw [C.letters_put ha hE]
    exact alpha.mask _ ha _ hE _ _ hfield

include rows out in
theorem row_iff {x : Head n (p.stage i).D.bits} (hx : x ∈ C.parts.left) :
    (∀ j, (T.A (C.letters x j)).row = (T.C (z j)).row) ↔
      (∀ j, C.parts.field j = true → leftBit p i l γ x j) := by
  have mem := (rows.exact (C.parts.get x)).mp ((C.parts.mem_left x).mp hx).1
  have eq (j : Fin m) : (T.A (C.letters x j)).row =
      tag (recover C.parts.field (p.stage i).D J (C.parts.get x)) j := by
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hx
    obtain ⟨E,hE,rfl⟩ := List.mem_map.mp h
    rw [C.letters_put ha hE,C.parts.get_put ha]
    exact rows.code _ ha _ hE _
  simp only [eq,out.code,leftBit]
  rw [← recovered C.parts.field (p.stage i).D J γ l x out.jbits]
  exact ⟨rows.uniq _ mem.2.2 _ out.mem,fun h j => congrArg (fun y => tag y j) h⟩

include geo rows out alpha layers in
theorem wiring :
    Wiring p i l γ (C.inputs (p.stage i).D) T z slot C.loc C.parts.field := by
  refine ⟨letters p i C T slot l γ z J pool tag A B geo out alpha,
    geo.outer,geo.off,geo.cover,fun _ _ => rfl,fun _ _ => rfl,?_,?_,?_,?_⟩
  · intro y hy j hj
    exact (rows.right _ hy j hj).trans (out.jbits j hj)
  · intro x hx
    exact row_iff p i C T slot l γ z J pool tag guard A B rows out hx
  · intro x hx
    have mem := (rows.exact _).mp ((C.parts.mem_left x).mp hx).1
    rw [layers.donor]
    exact and_iff_right mem.2.1
  · intro y hy req
    exact (layers.membership y req).mp hy

include geo rows out alpha layers in
theorem realizes :
    Realizes p i l γ (C.inputs (p.stage i).D) T.tensor z (pack C.loc l.1) :=
  wired p i l γ _ T z slot C.loc C.parts.field
    (wiring p i C T slot l γ z J pool tag guard A B tail geo rows out alpha layers)
    (fun _ _ => covers p i C T slot l γ z J pool tag guard A B tail geo rows out layers)

end MSSC.RAM.Flow.MosaicK
