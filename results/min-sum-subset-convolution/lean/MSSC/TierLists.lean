import MSSC.TierArrange
import MSSC.TierRecipient

/-! The allowed targets and right operands for a split can be
generated independently. Their valid pairs recover the whole split
once, with its actual role permutation. -/
namespace MSSC.Covering.Tier
open Mixed Quota Join

variable {n : Nat} {p : List Nat} {is : List (Fin n)} {B : Shape}
  {c : Cut n} {q w : List Tint} {v : Index n}

def allowed (f : List Tint → Nat) (n : Nat) (B : Shape) (p : List Nat) :=
  patterns (slices f n B p)

variable (f : List Tint → Nat)

theorem slices_perm (hp : (List.range n).Perm p) (len : B.flatten.length = n) :
    (coordinates (slices f n B p)).Perm (List.finRange n) := by
  rw [slices,parts_coords f (pos_length hp len)]
  exact positions_perm hp

theorem slices_nd (hp : (List.range n).Perm p) (len : B.flatten.length = n) :
    (coordinates (slices f n B p)).Nodup :=
  (slices_perm f hp len).symm.nodup (List.nodup_finRange n)

theorem slices_cover (hp : (List.range n).Perm p) (len : B.flatten.length = n) (i : Fin n) :
    i ∈ coordinates (slices f n B p) :=
  (slices_perm f hp len).mem_iff.mpr (List.mem_finRange i)

theorem allowed_nodup (hp : (List.range n).Perm p) (len : B.flatten.length = n) :
    (allowed f n B p).Nodup := by
  apply List.Pairwise.of_map (S:=Ne) Fin.val (fun _ _ ne eq => ne (congrArg _ eq))
  rw [allowed,patterns_values (slices_nd f hp len)]
  exact sumProducts_nodup (slices_nd f hp len)

theorem mem_allowed (hp : (List.range n).Perm p) (len : B.flatten.length = n) (v : Index n) :
    v ∈ allowed f n B p ↔ Layer (slices f n B p) v := by
  rw [allowed,mem_patterns (slices_nd f hp len)]
  exact ⟨And.right,fun h => ⟨fun i _ => slices_cover f hp len i,h⟩⟩

variable (r : Roles)

def targets := allowed (target r)
def seconds := allowed (second r)

theorem split_perm (hp : (List.range n).Perm p) (len : B.flatten.length = n) :
    (recipients r (splitCuts n B p)).Perm (validLabels (targets r n B p) (seconds r n B p)) := by
  apply recipients_perm r (splitCuts_nodup hp len) (fun _ h => splitCuts_legal h)
    (allowed_nodup _ hp len) (allowed_nodup _ hp len)
  intro c hc
  exact (mem_layer r hp len hc).trans (and_congr
    (mem_allowed _ hp len _).symm (mem_allowed _ hp len _).symm)

end MSSC.Covering.Tier
