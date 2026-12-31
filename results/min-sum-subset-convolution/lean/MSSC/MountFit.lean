import MSSC.MountPlan

/-! The two control cells, all packet writes and the directory file
use representable values and lie below the source of the patch tape. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle

variable {n H W a : Nat}
    (A : Plan n) (p : Part n) (ps : List (Part n)) (i J B d x count base : Nat) (xs : List Nat)

theorem words_fit (low : 80 ≤ base) (high : base+xs.length ≤ a)
    (fit : ∀ h ∈ xs, Data W (h : Int)) :
    ∀ e ∈ words base xs, 80 ≤ e.1 ∧ e.1 < a ∧ Data W (e.2 : Int) := by
  intro e he
  have bounds := (words_mem base xs e.1).mp (List.mem_map_of_mem he)
  exact ⟨by omega,by omega,fit _ (words_val base xs he)⟩

theorem fields_fit (low : 80 ≤ A.pt p)
    (mid : A.pt p+2*(A.keys p).length+8 ≤ A.work p)
    (room : PayK.reservedLimit n (A.work p) (2^(p.maps i).bits) (A.keys p).length B ≤ A.setup p J)
    (top : A.root p+3 ≤ base) (last : Addr H W base)
    (bits : 2*n+2*(p.maps i).bits+7 ≤ W) :
    ∀ e ∈ A.writes p i J B, 80 ≤ e.1 ∧ e.1 < base ∧ Data W (e.2 : Int) := by
  have hi : A.setup p J ≤ A.root p := by unfold setup; omega
  have far := last.down (Nat.le_trans room (Nat.le_trans hi (by omega)))
  have bound := (PayK.reserveLayout (Nat.le_refl B) far room).right
  intro e he
  rw [writes,List.mem_cons,fields,List.mem_append] at he
  rcases he with rfl | heads | raw
  · exact ⟨by dsimp; omega,by dsimp; omega,(last.down (Nat.zero_le _)).data⟩
  · refine words_fit (A.setup p J) _ (by omega) ?_
      (header_fit p i (A.pt p) (A.work p) B (A.keys p) (by omega) far) e heads
    rw [header_length]
    unfold setup ScoreK.offset at *
    omega
  · refine words_fit (A.pt p) _ low ?_
      (blank_fit p i (A.work p) B (A.keys p) bits far) e raw
    rw [CollectK.blank_length]
    omega

theorem state_fit (lo : 100 ≤ d) (sep : d ≤ base) (high : base+xs.length ≤ a)
    (last : Addr H W base) (far : Addr H W x) (num : Data W (count : Int))
    (fit : ∀ h ∈ xs, Data W (h : Int))
    (low : ∀ p ∈ ps, 80 ≤ A.pt p)
    (mid : ∀ p ∈ ps, A.pt p+2*(A.keys p).length+8 ≤ A.work p)
    (room : ∀ p ∈ ps,
      PayK.reservedLimit n (A.work p) (2^(p.maps i).bits) (A.keys p).length B ≤ A.setup p J)
    (top : ∀ p ∈ ps, A.root p+3 ≤ base)
    (bits : ∀ p ∈ ps, 2*n+2*(p.maps i).bits+7 ≤ W) :
    ∀ e ∈ A.state ps i J B d x count base xs, 80 ≤ e.1 ∧ e.1 < a ∧ Data W (e.2 : Int) := by
  intro e he
  rw [state,List.mem_append,List.mem_append] at he
  rcases he with ctrl | part | data
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at ctrl
    rcases ctrl with rfl | rfl
    · exact ⟨by dsimp; omega,by dsimp; omega,num⟩
    · exact ⟨by dsimp; omega,by dsimp; omega,far.data⟩
  · obtain ⟨p,hp,mem⟩ := List.mem_flatMap.mp part
    obtain ⟨l,h,w⟩ := A.fields_fit p i J B base (low p hp) (mid p hp) (room p hp)
      (top p hp) last (bits p hp) e mem
    exact ⟨l,by omega,w⟩
  · exact words_fit base xs (by omega) high fit e data

end MSSC.RAM.Flow.MountK.Plan
