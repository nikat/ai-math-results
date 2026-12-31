import MSSC.MountSafe

/-! Installing the split table supplies every blank packet and its
reader while keeping all source references outside the dense slots. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK SweepK CollectK

variable {n β k q i B j J H W d x a b count base : Nat} {f g h : Table n}
    {R : Nat → Prop} {v : Mem} {ps : List (Part n)}
    {xs : List Nat} {A : Plan n}

variable (s : A.Setup ps i J B base β k q j H W d f g h R v)
    (stored : SweepK.Stored H W d j a b R v (A.state ps i J B d x count base xs))

include s stored

theorem Setup.blank (p : Part n) (hp : p ∈ ps) :
    ∃ a', SweepK.Blank p β k f g h q i B j J (J+1) H W (A.stable ps i J B R)
      (A.updated ps i J B d x count base xs v) (A.root p) a' (A.work p) (A.pt p)
      (A.keys p) (SweepK.slots ps A.pt A.keys) := by
  obtain ⟨a',source⟩ := s.read p hp
  have site := s.site p hp
  have low (u : Part n) (hu : u ∈ ps) := (s.site u hu).valid
  have anchor := s.anchor stored
  have nt := A.table_nd ps i J B d x count base xs stored.nd
  have cap := s.cap p hp
  have outside (l : Nat) (hl : R l) : l ∉ SweepK.slots ps A.pt A.keys := by
    intro h
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
    exact s.fixed_off stored u hu hl
  have found := MountK.located (I:=J+1) s.positive source anchor
    (A.pad_eq ps i J B d x count base xs v stored.nd p hp)
    (fun _ h => Or.inl h) site.gap (s.safe p hp)
  refine ⟨a',found,site.keys,A.packet_tape ps i J B d x count base xs v stored.nd p hp,
    header_tape p i J _ _ _ B _ site.valid
      (A.head_tape ps i J B d x count base xs v stored.nd p hp),
    (anchor _ cap.1.1).trans cap.2,site.low,site.mid,Nat.lt_succ_self _,site.room,?_,?_,
    ⟨Or.inl cap.1.1,cap.1.2⟩,s.safe p hp,
    fun l hl => outside l (source.need l hl).1,
    A.header_off ps i J B low nt p hp,outside _ cap.1.1⟩
  · intro l hl hr
    exact ⟨Or.inr ((A.set_iff ps i J B l low).mpr ⟨p,hp,Or.inr ⟨hl,hr⟩⟩),
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 49 < 80) (Nat.le_trans site.low hl))⟩
  · intro l hl hr
    have mid := site.mid
    have gap := site.gap
    have small := site.low
    have reach : 80 ≤ A.setup p J := Nat.le_trans small (Nat.le_trans
      (Nat.le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))
      (Nat.le_trans mid (Nat.le_trans (Nat.le_add_right ..) gap)))
    exact ⟨Or.inr ((A.set_iff ps i J B l low).mpr ⟨p,hp,Or.inl ⟨hl,hr⟩⟩),
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : 49 < 80) (Nat.le_trans reach hl))⟩

end MSSC.RAM.Flow.MountK.Plan
