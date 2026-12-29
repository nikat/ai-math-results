import HeapBounds.PartnerCoordinates

/-!
# Stability of the scheduled pair

Reordering the 31 ranks while preserving the transcript fixes
the four local types. The other types are unchanged outside the
pair. Therefore the same assignment is used on the resampled array.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Lower (compress block position block_disjoint raw7 take03 cap03 remainder start aligned same held capHeld)

structure Slot (k : ℕ) where
  i : ℕ
  j : ℕ
  y : ℕ
  left : i < 2^k/16
  right : j < 2^k/16
  diff : i ≠ j
  last : y < 2^k/32

variable {k : ℕ} {s t : Sample k} {p : Slot k}

def Slot.site (p : Slot k) (s : Sample k) := matchSite s p.left p.right p.diff p.last

def Exterior (p : Slot k) (s t : Sample k) :=
  ∀ x, x ∉ Set.range (p.site s) → s x = t x

theorem place_mem {x : Fin (2^k-1)} (a : x ∈ Set.range (p.site s)) :
    x = lastKey p.last ∨ x ∈ Set.range (pairSite s p.left) ∨
      x ∈ Set.range (pairSite s p.right) := by
  obtain ⟨z,rfl⟩ := a
  by_cases f : z.val = 0
  · exact Or.inl (by rw [show z = 0 by omega]; rfl)
  by_cases r : z.val < 16
  · exact Or.inr (Or.inl ⟨⟨z.val-1,by omega⟩,by simp [Slot.site,matchSite,r,show z ≠ 0 by omega]⟩)
  · exact Or.inr (Or.inr ⟨⟨z.val-16,by omega⟩,by simp [Slot.site,matchSite,r,show z ≠ 0 by omega]⟩)

theorem block_equal (a : Exterior p s t) (c : Fin (2^k))
    (l : c ≠ source s (2*p.i)) (l' : c ≠ source s (2*p.i+1))
    (r : c ≠ source s (2*p.j)) (r' : c ≠ source s (2*p.j+1)) :
    seven s c = seven t c := by
  by_cases h : c.val < 2^k/8
  · apply seven_congr h
    intro v
    apply a
    intro hm
    rcases place_mem hm with e|⟨m,e⟩|⟨m,e⟩
    · have eq : position (2^k/8) c.val v.val = 2^k/32+p.y-1 := congrArg Fin.val e
      have := p.last
      unfold position at eq
      split_ifs at eq <;> omega
    · rcases pair_range s p.left m with z | ⟨b,hb,u,x,z⟩
      · exact freeSite_ne_block p.left h v (z.symm.trans e)
      · rcases hb with rfl|rfl
        · exact block_disjoint h u l v x (e.symm.trans z)
        · exact block_disjoint h u l' v x (e.symm.trans z)
    · rcases pair_range s p.right m with z | ⟨b,hb,u,x,z⟩
      · exact freeSite_ne_block p.right h v (z.symm.trans e)
      · rcases hb with rfl|rfl
        · exact block_disjoint h u r v x (e.symm.trans z)
        · exact block_disjoint h u r' v x (e.symm.trans z)
  · simp [seven,h]

structure Alike (s t : Sample k) : Prop where
  kinds : ∀ c, kind (seven s c) = kind (seven t c)

namespace Alike

theorem buckets (h : Alike s t) (d : ℕ) : bucket s d = bucket t d := by
  simp only [bucket,h.kinds]

theorem counts (h : Alike s t) (d : ℕ) : raw7 d k s = raw7 d k t := by
  rw [← bucket_length,← bucket_length,h.buckets]

theorem quota_eq (h : Alike s t) : take03 k s = take03 k t := by
  simp only [take03,h.counts,cap03]

theorem remainders (h : Alike s t) (d : ℕ) :
    remainder d k s = remainder d k t := by
  simp only [remainder,h.counts,h.quota_eq]

theorem starts (h : Alike s t) (d : ℕ) : start d k s = start d k t := by
  simp only [start,h.quota_eq,h.remainders]

theorem aligned_eq (h : Alike s t) (d : ℕ) : same d k s = same d k t := by
  simp only [same,Lower.aligned,h.remainders,h.starts]

theorem held_eq (h : Alike s t) : held k s = held k t := by
  simp only [held,h.aligned_eq,capHeld]

theorem addresses (h : Alike s t) (x : ℕ) : address s x = address t x := by
  have r : run s x = run t x := by simp only [run,h.starts]
  have u (d : ℕ) : offset s d = offset t d := by simp only [offset,h.quota_eq]
  simp only [address,r,u,h.quota_eq,h.starts]

theorem sources (h : Alike s t) (x : ℕ) : source s x = source t x := by
  let getAt (xs : List (Fin (2^k))) (r : ℕ) : Fin (2^k) :=
    if hr : r < xs.length then xs.get ⟨r,hr⟩ else ⟨0,Nat.two_pow_pos k⟩
  change getAt (bucket s (address s x).1) (address s x).2 =
    getAt (bucket t (address t x).1) (address t x).2
  rw [h.addresses,h.buckets]

theorem reserved (h : Alike s t) (x : ℕ) : Reserved s x ↔ Reserved t x := by
  simp only [Reserved,firstPair,h.starts,h.held_eq]

theorem places (h : Alike s t) (p : Slot k) : p.site s = p.site t := by
  have r {i} (hi : i < 2^k/16) : pairSite s hi = pairSite t hi := by
    unfold pairSite
    dsimp only
    simp only [h.sources]
  apply Function.Embedding.ext
  intro x
  simp only [Slot.site,matchSite,r]

end Alike

variable {d : Bool}

def Recorded (p : Slot k) (s t : Sample k) (d : Bool) :=
  observed d (compress (p.site s) s) = observed d (compress (p.site s) t)

theorem schedule (a : Exterior p s t) (m : Recorded p s t d) : Alike s t := by
  obtain ⟨l,r,_⟩ := features m
  have first := (read_first s s p.left p.right p.diff p.last).1.symm.trans
    (l.trans (read_first s t p.left p.right p.diff p.last).1)
  have second := (read_second s s p.left p.right p.diff p.last).1.symm.trans
    (r.trans (read_second s t p.left p.right p.diff p.last).1)
  constructor
  intro c
  by_cases b : c = source s (2*p.i)
  · subst c; exact congrArg Prod.fst first
  by_cases f : c = source s (2*p.i+1)
  · subst c; exact congrArg Prod.snd first
  by_cases g : c = source s (2*p.j)
  · subst c; exact congrArg Prod.fst second
  by_cases h : c = source s (2*p.j+1)
  · subst c; exact congrArg Prod.snd second
  rw [block_equal a _ b f g h]

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.schedule
#print axioms HeapBounds.HeldSites.Calendar.Alike.places
