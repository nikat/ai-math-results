import MSSC.SweepState
import MSSC.SweepErase

/-! Translate the accumulated changes below the workspace into
complete split packets. Row numbers may differ between batches. -/
namespace MSSC.RAM.Flow.SweepK
open CollectK Covering Covering.Bundle

variable {α : Type} {n β k i V y : Nat} {f g h : Table n}
    {m t : Mem} {R : Nat → Prop} {xs : List Request}
    {ps : List α} {part : α → Part n} {base work : α → Nat}
    {labels : α → List (Join.Label n)}
    (perm : (xs.map erase).Perm
      (allRequests ps part (slotOf base labels) (fun _ _ => 0) labels β k f g h i V))

include perm

theorem dst_of_perm {e : Request} (he : e ∈ xs) :
    ∃ p ∈ ps, e.dst = slotOf base labels p := by
  have mem := perm.mem_iff.mp (List.mem_map_of_mem (f:=erase) he)
  obtain ⟨p,hp,hit⟩ := List.mem_flatMap.mp mem
  exact ⟨p,hp,requests_dst (part p) β k f g h i V (slotOf base labels p) (fun _ => 0)
    (labels p) (erase e) hit⟩

theorem targets_of_perm (lo : ∀ p ∈ ps, 80 ≤ base p)
    (hi : ∀ p ∈ ps, base p+2*(labels p).length+8 ≤ y) : Targets y xs := by
  intro e he
  obtain ⟨p,hp,eq⟩ := dst_of_perm perm he
  rw [eq,slotOf,slot]
  have := lo p hp
  have := hi p hp
  omega

theorem clear_of_perm (off : ∀ p ∈ ps, ¬R (slotOf base labels p)) : Clear R xs := by
  intro e he
  obtain ⟨p,hp,eq⟩ := dst_of_perm perm he
  rw [eq]
  exact off p hp

theorem packets_of_delta (lo : ∀ p ∈ ps, 80 ≤ base p)
    (hi : ∀ p ∈ ps, base p+2*(labels p).length+8 ≤ y)
    (sep : PacketApart ps base labels)
    (keys : ∀ p ∈ ps, (labels p).Perm (part p).keys)
    (input : ∀ p ∈ ps, QuotaK.Tape m (base p) (blank (part p) i (work p) (labels p)))
    (step : Delta y m t xs) :
    ∀ p ∈ ps, QuotaK.Tape t (base p)
      (StageK.packet (part p) β k f g h i V (work p) (labels p)) := by
  let u : Mem := fun j => m j + ↑(owed (xs.map erase) j)
  have out := (install_packets β k f g h part i V ps base work (fun _ _ => 0) labels
    lo sep keys input perm (t:=u) (fun _ _ => rfl)).1
  intro p hp
  apply QuotaK.tape_congr (out p hp)
  intro j hj top
  rw [StageK.packet_length] at top
  have := lo p hp
  have := hi p hp
  dsimp only [u]
  rw [owed_erase]
  exact step j (by unfold zone; omega)

end MSSC.RAM.Flow.SweepK
