import MSSC.MosaicLinked

/-! The two grids read four offset tapes and the prepared input axes.
Every other read lies in a header, request tape or fixed register. -/
namespace MSSC.RAM.Flow.DocketK
open Covering Covering.Bundle Kron FuseK DonorK GridK MosaicK

variable {n u v b c s r K J w digit x dir rem : Nat}
    (P : Batch n u v b c s w K) (Z : Engine u v b c s r K J w digit) (st : Mem) (k : Nat)

theorem reads {j : Nat}
    (h : GridK.reads (P.G Z st) (P.F Z st) x dir rem P.startAt k j) :
    j = x-10 ∨ (dir+13*rem ≤ j ∧ j < dir+13*rem+13) ∨
    (P.a₁ ≤ j ∧ j < P.a₁+2*P.C.parts.heads.length) ∨
    (P.b₁ ≤ j ∧ j < P.b₁+2*P.C.parts.tails.length) ∨
    (P.a₂ ≤ j ∧ j < P.a₂+2) ∨
    (P.b₂ ≤ j ∧ j < P.b₂+2*P.C.parts.right.length) ∨
    (132*2^n ≤ j ∧ j < 134*2^n) ∨
    (P.startAt ≤ j ∧ j < P.startAt+4*k) ∨ j = 32 ∨ (40 ≤ j ∧ j ≤ 42) := by
  simp only [GridK.reads,Grid.reads,Batch.G,Batch.F,expand,List.length_map,
    List.length_cons,List.length_nil,List.mem_map] at h
  rcases h with ptr | header | lhs | rhs | rest
  · exact .inl ptr
  · exact .inr (.inl header)
  · right; right
    rcases lhs with ha | hb | ⟨_,⟨a,ha,rfl⟩,_,⟨E,he,rfl⟩,eq⟩
    · exact .inl ha
    · exact .inr (.inl hb)
    · right; right; right; right; left
      rw [eq,P.C.mixed_address Z.hk Z.a₀ ha he]
      have := (P.C.parts.put a E).2.isLt
      omega
  · right; right; right; right
    rcases rhs with ha | hb | ⟨_,⟨a,_,rfl⟩,_,⟨E,_,rfl⟩,eq⟩
    · exact .inl ha
    · exact .inr (.inl hb)
    · right; right; left
      change j = 133*2^n+E.val at eq
      have := E.isLt
      omega
  · right; right; right; right; right; right; right
    exact rest

end MSSC.RAM.Flow.DocketK
