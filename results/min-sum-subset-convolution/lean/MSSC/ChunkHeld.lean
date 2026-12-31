import MSSC.ChunkCorrection

/-! Translate the family protection predicate to the two intervals
used by the buffered correction reader. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Bundle ExactFilter ScoreK BundleK

variable {V H W T a d A B : Nat} {m t v : Mem} {R : Nat → Prop} {c : Cmd}
variable {n β k i j q L J b K x t₀ : Nat} {r : Roles} {f g h : Table n}
    (p : Part n) (ps : List (Part n))
variable {I z y : Nat} {ls : List (Join.Label n)}

theorem held_region (lo : 135*2^n ≤ b) (room : b ≤ x-offset (I-1)-3)
    (need : ∀ j, fixed R j → Exact.stable (familyRegion p.plan b x I) j)
    (l : Nat) (hl : held R l) :
    ShiftK.stable (p.stage i) x l ∧ l ≠ 55 ∧ (l < b ∨ x-offset (I-1)-3 ≤ l) := by
  rcases hl with (hl|hl)|hl
  · obtain ⟨⟨st,off,_,_,_,ne⟩,_⟩ := need l hl
    exact ⟨st,by omega,off⟩
  all_goals
    have := Nat.two_pow_pos n
    unfold ShiftK.stable KeyK.kept QuotaK.retained
    omega

theorem post_eval
    (rd : PayK.Ready p.plan p.field p.opened p.maps β k q f g h i V I H W b b x
      (storage n ls.length) m ls)
    (whole : p.plan.Whole p.field) (hk : k ≤ β) (pos : 0 < V)
    (width : 2*n+2*(p.maps i).bits+7 ≤ W)
    (bits : AxisK.digits n β q+4 ≤ W) (fits : V ≤ 2^q) (zero : m 2 = 0) (one : m 3 = 1)
    (need : ∀ j, fixed R j → Exact.stable (familyRegion p.plan b x I) j) :
    ∃ t l, l ≤ cost (p.stage i) (AxisK.digits n β q) ls.length (p.hits β k f g h i V) ∧
      Eval H W correction m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧
      t 27 = ↑(count V (p.genuine β k f g h)) ∧ t 55 = (p.genuine β k f g h).cap ∧
      (∀ j, held R j → t j = m j) := by
  obtain ⟨t,l,time,ev,z,o,ans,cap,fr⟩ := correction_eval p.plan p.field p.opened p.maps rd
    whole hk pos width bits fits zero one
  refine ⟨_,_,time,ev,z,o,ans,cap,?_⟩
  intro l hl
  have room := rd.room
  rw [reserve_eq] at room
  have := Nat.two_pow_pos (p.maps i).bits
  obtain ⟨st,ne,off⟩ := held_region (i:=i) p rd.lo (by omega) need l hl
  exact fr l st ne off

end MSSC.RAM.Flow.ChunkK
