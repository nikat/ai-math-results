import MSSC.OrbitRows
import MSSC.OrbitPools
import MSSC.OrbitGather
import MSSC.OrbitTag

/-! Group the actual representatives without padding the head lists.
An output has a unique group, even if several shift addresses reach it. -/
namespace MSSC.RAM.Flow.OrbitK
open Covering GridK MosaicK

variable {n : Nat} (F : Fin n → Bool) (D : MapSpec n) (J : Index n)

variable (R m : Nat)

def groups := pools (R^m) (rows F D J)

theorem group_bound (pos : 0 < R) :
    (groups F D J R m).length * R^m * 2^D.bits <
      2^wt (active F J) * D.kernel (mask fun i => !active F J i) + R^m * 2^D.bits := by
  rw [←rows_count,←Nat.add_mul]
  exact Nat.mul_lt_mul_of_pos_right (pools_length _ _ (Nat.pow_pos pos)) (Nat.two_pow_pos _)

theorem gather_bound (ok : Index n → Bool) (tails : List (Index n))
    (nd : tails.Nodup) (inner : ∀ E ∈ tails, innerMask F E = E) :
    ((groups F D J R m).map fun pool => (heads F D J pool ok).length * tails.length).sum ≤
      2^wt (active F J) * D.kernel (mask fun i => !active F J i) * 2^(n-wt F) := by
  rw [←rows_count,Nat.mul_comm _ (2^D.bits)]
  exact gathered_tails _ F D J _ ok tails nd inner

variable (pool : List (Index n)) (hp : pool ∈ groups F D J R m)

include hp in
theorem group_sub : pool ⊆ rows F D J := by
  intro E he
  rw [←pools_flatten (R^m) (rows F D J)]
  exact List.mem_flatten.mpr ⟨pool,hp,he⟩

variable (l : Join.Label n) (right : ∀ j, F j = true → bitsOf J j = bitsOf l.2 j)

include right in
theorem group_exists : ∃ g ∈ groups F D J R m, base F D (shiftFor F D J l) l ∈ g := by
  have h := selected F D J l right
  rw [←pools_flatten (R^m) (rows F D J)] at h
  exact List.mem_flatten.mp h

include hp right in
theorem group_unique {g : List (Index n)} (hg : g ∈ groups F D J R m)
    {a b : Mask.Addr D.bits} (ha : base F D a l ∈ pool) (hb : base F D b l ∈ g) :
    pool = g := by
  have same := unique F D J l right a b (group_sub F D J R m pool hp ha)
    (group_sub F D J R m g hg hb)
  rw [same] at ha
  exact pool_unique _ _ (rows_nodup F D J) hp hg ha hb

end MSSC.RAM.Flow.OrbitK
