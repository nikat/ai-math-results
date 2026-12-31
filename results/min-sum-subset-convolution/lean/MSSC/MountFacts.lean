import MSSC.MountPlan

/-! A nonoverlapping state image installs the sweep parameters,
each split's control words and blank packet, and the full docket. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle

variable {n : Nat} (A : Plan n) (ps : List (Part n)) (i J B d x count base : Nat)
    (xs : List Nat) (v : Mem)

def updated := install v (A.state ps i J B d x count base xs)

local notation "t" => A.updated ps i J B d x count base xs v

variable (nd : ((A.state ps i J B d x count base xs).map Prod.fst).Nodup)
include nd

theorem start_eq : t (d-1) = x :=
  install_at v _ nd (d-1,x) (List.mem_cons_of_mem _ List.mem_cons_self)

theorem count_eq : t (d-2) = count :=
  install_at v _ nd (d-2,count) List.mem_cons_self

theorem image_tape : QuotaK.Tape t base xs := by
  apply words_tape
  intro y hy
  exact install_at v _ nd y (List.mem_append_right _ (List.mem_append_right _ hy))

theorem table_nd : ((A.table ps i J B).map Prod.fst).Nodup := by
  rw [state,List.map_append,List.map_append,List.nodup_append] at nd
  exact (List.nodup_append.mp nd.2.1).1

variable (p : Part n) (hp : p ∈ ps)
include hp

theorem writes_at (y : Nat × Nat) (hy : y ∈ A.writes p i J B) : t y.1 = y.2 :=
  install_at v _ nd y (List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨p,hp,hy⟩)))

theorem pad_eq : t (A.root p+2) = 0 :=
  A.writes_at ps i J B d x count base xs v nd p hp (A.root p+2,0) List.mem_cons_self

theorem packet_tape :
    QuotaK.Tape t (A.pt p) (CollectK.blank p i (A.work p) (A.keys p)) := by
  apply words_tape
  intro y hy
  exact A.writes_at ps i J B d x count base xs v nd p hp y
    (List.mem_cons_of_mem _ (List.mem_append_right _ hy))

theorem head_tape :
    QuotaK.Tape t (A.setup p J) (MountK.header p i (A.pt p) (A.work p) B (A.keys p)) := by
  apply words_tape
  intro y hy
  exact A.writes_at ps i J B d x count base xs v nd p hp y
    (List.mem_cons_of_mem _ (List.mem_append_left _ hy))

end MSSC.RAM.Flow.MountK.Plan
