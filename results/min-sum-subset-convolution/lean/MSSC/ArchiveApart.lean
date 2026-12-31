import MSSC.MountTape

/-! Each split occupies its own interval from the beginning of its
packet through its reset word. Ordered intervals separate all writes. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle

variable {n i J B base : Nat} {A : Plan n} {p : Part n}

section
variable (site : A.Site p i J B base)
include site

theorem Site.packet_end : A.pt p+2*(A.keys p).length+8 ≤ A.setup p J :=
  Nat.le_trans site.mid (Nat.le_trans (Nat.le_add_right ..) site.gap)

theorem Site.writes_range {l : Nat} (mem : l ∈ (A.writes p i J B).map Prod.fst) :
    A.pt p ≤ l ∧ l < A.root p+3 := by
  have last := site.packet_end
  have room := site.valid
  rw [writes,List.map_cons,List.mem_cons,fields,List.map_append,List.mem_append,
    heads,packet,words_mem,words_mem,header_length,CollectK.blank_length] at mem
  change l = A.root p+2 ∨ _ at mem
  unfold setup at *
  omega

theorem Site.writes_nodup : ((A.writes p i J B).map Prod.fst).Nodup := by
  have last := site.packet_end
  have room := site.valid
  rw [writes,List.map_cons,List.nodup_cons,fields,List.map_append,heads,packet]
  refine ⟨?_,List.nodup_append.mpr ⟨words_nodup ..,words_nodup ..,?_⟩⟩
  · rw [List.mem_append,words_mem,words_mem,header_length,CollectK.blank_length]
    dsimp only
    unfold setup at *
    omega
  · intro l hl k hk
    rw [words_mem] at hl
    rw [words_mem,CollectK.blank_length] at hk
    omega
end

variable (A : Plan n) (ps : List (Part n)) (i J B d x count base : Nat) (xs : List Nat)
    (site : ∀ p ∈ ps, A.Site p i J B base)
    (apart : ps.Pairwise fun p q => A.root p+3 ≤ A.pt q)

include site apart

theorem packet_apart : CollectK.PacketApart ps A.pt A.keys := by
  apply apart.imp_of_mem
  intro p q hp _ h
  have endPt := (site p hp).packet_end
  unfold setup at endPt
  left
  omega

theorem table_nodup : ((A.table ps i J B).map Prod.fst).Nodup := by
  rw [table,List.map_flatMap]
  refine List.pairwise_flatMap.mpr ⟨fun p hp => (site p hp).writes_nodup,?_⟩
  apply apart.imp_of_mem
  intro p q hp hq sep l hl k hk
  have lp := (site p hp).writes_range hl
  have kq := (site q hq).writes_range hk
  omega

theorem state_nodup (lo : 100 ≤ d) (low : ∀ p ∈ ps, d ≤ A.pt p) (mid : d ≤ base) :
    ((A.state ps i J B d x count base xs).map Prod.fst).Nodup := by
  have limits (l : Nat) (hl : l ∈ (A.table ps i J B).map Prod.fst) :
      d ≤ l ∧ l < base := by
    rw [table,List.map_flatMap] at hl
    obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp hl
    have bounds := (site p hp).writes_range mem
    exact ⟨Nat.le_trans (low p hp) bounds.1,Nat.lt_of_lt_of_le bounds.2 (site p hp).endAt⟩
  rw [state,List.map_append,List.map_append]
  refine List.nodup_append.mpr ⟨?_,List.nodup_append.mpr
    ⟨A.table_nodup ps i J B base site apart,words_nodup ..,?_⟩,?_⟩
  · simp [show d-2 ≠ d-1 by omega]
  · intro l hl k hk
    have := limits l hl
    rw [words_mem] at hk
    omega
  · intro l hl k hk
    simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at hl
    rw [List.mem_append,words_mem] at hk
    rcases hk with ht | ht
    · have := limits k ht
      omega
    · omega

end MSSC.RAM.Flow.MountK.Plan
