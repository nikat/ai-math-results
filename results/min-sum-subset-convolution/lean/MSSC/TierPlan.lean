import MSSC.TierChecks
import MSSC.TierLists
import MSSC.TierValid
import MSSC.ChooseCore

/-! Compile the split and a chosen set of donor checks to per-key
quota descriptions. The checks may select any of the slices. -/
namespace MSSC.Covering.Tier
open Mixed Quota Join RAM.Flow.QuotaK

structure Plan (n : Nat) where
  r : Roles
  B : Shape
  order : List Nat
  D : MapSpec n
  checks : List (Part n)
  hp : (List.range n).Perm order
  len : B.flatten.length = n
  sub : ∀ q ∈ checks, q ∈ slices (first r) n B order
  valid : ∀ E, D.valid E = true ↔ Layer checks E

namespace Plan
variable {n : Nat} (s : Plan n)

def ts := targets s.r n s.B s.order
def js := seconds s.r n s.B s.order
def cuts := splitCuts n s.B s.order

theorem ht : s.ts.Nodup := allowed_nodup (target s.r) s.hp s.len
theorem hj : s.js.Nodup := allowed_nodup (second s.r) s.hp s.len
theorem exact_pairs : (recipients s.r s.cuts).Perm (validLabels s.ts s.js) :=
  split_perm s.r s.hp s.len

def tp := slices (target s.r) n s.B s.order
def jp := slices (second s.r) n s.B s.order

variable (u : Mask.Addr s.D.bits) (g : Index n)

def left := leftDesc s.D u g s.tp (leftEnabled s.D u g s.tp s.checks)
def right := rightDesc s.D u g s.jp (rightEnabled s.D u g s.jp)

theorem left_good : (s.left u g).Good true :=
  leftDesc_good _ _ _ _ (slices_nd (target s.r) s.hp s.len)
    (fun _ h => parts_bound (target_le s.r) (Nat.le_of_eq s.len) h)

theorem right_good : (s.right u g).Good false :=
  rightDesc_good _ _ _ _ (slices_nd (second s.r) s.hp s.len)
    (fun _ h => parts_bound (second_le s.r) (Nat.le_of_eq s.len) h)

theorem left_perm :
    ((s.left u g).list true).Perm (leftGroup s.D u s.ts g.val) := by
  apply leftDesc_exact s.D u g (slices_nd (target s.r) s.hp s.len) s.ht
    (fun i _ => slices_cover _ s.hp s.len i)
    (mem_allowed (target s.r) s.hp s.len) s.valid (shared s.r s.sub)

theorem right_perm :
    ((s.right u g).list false).Perm (rightGroup s.D u s.js g.val) :=
  rightDesc_exact s.D u g (slices_nd (second s.r) s.hp s.len) s.hj
    (fun i _ => slices_cover _ s.hp s.len i)
    (mem_allowed (second s.r) s.hp s.len)

theorem left_length : (s.left u g).parts.length ≤ s.B.length+1 := by
  apply Nat.le_trans (leftDesc_length _ _ _ _ _)
  rw [tp,slices,parts_length]
  exact Nat.le_refl _

theorem right_length : (s.right u g).parts.length ≤ s.B.length+1 := by
  apply Nat.le_trans (rightDesc_length _ _ _ _ _)
  rw [jp,slices,parts_length]
  exact Nat.le_refl _

theorem left_span : (s.left u g).span ≤ 3*(s.B.length+1)+n := by
  apply Nat.le_trans (leftDesc_span _ _ _ _ (slices_nd (target s.r) s.hp s.len))
  rw [slices,parts_length]
  exact Nat.le_refl _

theorem right_span : (s.right u g).span ≤ 3*(s.B.length+1)+n := by
  apply Nat.le_trans (rightDesc_span _ _ _ _ (slices_nd (second s.r) s.hp s.len))
  rw [slices,parts_length]
  exact Nat.le_refl _

end Plan
end MSSC.Covering.Tier
