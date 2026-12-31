import MSSC.MountSetup

/-! A split occupies the interval from its packet through the end of
the key workspace. Disjoint intervals protect every other split's
packet and correction header, regardless of their order in the list. -/
namespace MSSC.RAM.Flow.MountK.Plan
open Covering Covering.Bundle ScoreK BundleK CollectK

variable {n i J B base : Nat} {A : Plan n} {ps : List (Part n)} {R : Nat → Prop}

def Separated (A : Plan n) (ps : List (Part n)) : Prop :=
  ps.Pairwise fun p q => KeyK.within p.plan (A.root p) ≤ A.pt q ∨
    KeyK.within q.plan (A.root q) ≤ A.pt p

theorem Separated.order (sep : A.Separated ps) {p q : Part n}
    (hp : p ∈ ps) (hq : q ∈ ps) :
    p = q ∨ KeyK.within p.plan (A.root p) ≤ A.pt q ∨ KeyK.within q.plan (A.root q) ≤ A.pt p := by
  have rel : ∀ ⦃u⦄, u ∈ ps → ∀ ⦃v⦄, v ∈ ps →
      u = v ∨ KeyK.within u.plan (A.root u) ≤ A.pt v ∨ KeyK.within v.plan (A.root v) ≤ A.pt u :=
    List.Pairwise.forall_of_forall_of_flip (fun _ _ => .inl rfl)
      (List.Pairwise.imp (fun h => .inr h) sep)
      (List.Pairwise.imp (fun h => .inr h.symm) sep)
  exact rel hp hq

private theorem work_le {p : Part n} (s : A.Site p i J B base) :
    A.work p ≤ A.setup p J :=
  Nat.le_trans (Nat.le_add_right ..) s.gap

private theorem packet_before {p : Part n} (s : A.Site p i J B base) :
    A.pt p+2*(A.keys p).length+8 ≤ KeyK.within p.plan (A.root p) := by
  have m := s.mid
  have h := work_le s
  unfold setup at h
  rw [KeyK.within_eq]
  omega

variable (sep : A.Separated ps) (site : ∀ p ∈ ps, A.Site p i J B base)

include sep site

theorem Separated.apart : PacketApart ps A.pt A.keys := by
  apply List.Pairwise.imp_of_mem _ sep
  intro p q hp hq h
  exact h.imp (Nat.le_trans (packet_before (site p hp))) (Nat.le_trans (packet_before (site q hq)))

theorem Separated.safe
    (safeR : ∀ p ∈ ps, ∀ l, fixed R l →
      Exact.stable (familyRegion p.plan (A.work p) (A.root p) (J+1)) l) :
    ∀ p ∈ ps, ∀ l, fixed (A.stable ps i J B R) l →
      Exact.stable (familyRegion p.plan (A.work p) (A.root p) (J+1)) l := by
  rintro p hp l ⟨hl,ne⟩
  rcases hl with prior | fresh
  · exact safeR p hp l ⟨prior,ne⟩
  obtain ⟨q,hq,h⟩ := (A.set_iff ps i J B l (fun u hu => (site u hu).valid)).mp fresh
  have lo := (site q hq).low
  have qm := (site q hq).mid
  have qw := work_le (site q hq)
  have pm := (site p hp).mid
  have pw := work_le (site p hp)
  unfold setup offset at h qw pw
  have bounds : A.pt q ≤ l ∧ l ≤ A.root q-7 := by
    have := (site q hq).valid
    unfold offset at this
    omega
  have frame : (l < A.root p-3 ∨ KeyK.within p.plan (A.root p) ≤ l) ∧
      (l < A.work p ∨ A.root p-offset J-3 ≤ l) := by
    have := (site p hp).valid
    unfold offset at this ⊢
    rcases sep.order hp hq with rfl | before | after
    · omega
    · have below := Nat.le_trans before bounds.1
      rw [KeyK.within_eq] at below ⊢
      omega
    · rw [KeyK.within_eq] at after
      omega
  have large : 80 ≤ l := Nat.le_trans lo bounds.1
  refine ⟨⟨⟨?_,frame.1.imp_right (fun ge => .inr (.inr ge))⟩,frame.2,
    by omega,by omega,by omega,by omega⟩,by omega⟩
  unfold KeyK.kept QuotaK.retained
  omega

end MSSC.RAM.Flow.MountK.Plan
