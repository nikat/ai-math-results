import HeapBounds.PartnerApart

/-!
# Conditional mean for a varying assignment

The multiplier can depend on all disjoint decisions. The proof
conditions separately on each possible physical embedding.
-/
namespace HeapBounds.HeldSites.Calendar
open HeapBounds.Shuffle HeapBounds.Seven HeapBounds.EarlyProgram HeapBounds.MarkedBuild
open HeapBounds.Inventory HeapBounds.Inventory.Lower.Fifteen
open HeapBounds.Inventory.Lower.Fifteen.Allocation HeapBounds.HeldVisit
open HeapBounds.HeldVisit.Posterior.Exact.Twin31 (Input)
open HeapBounds.HeldVisit.Posterior.Exact.Transfer31 (Balanced order)
open scoped Classical
noncomputable section

open Finset
open Lower (compress)
variable {k : ℕ} {a : Branch k}

abbrev Reading := Bool → Ranks 31 → ℝ

def Priceable (a : Branch k) (W : Sample k → ℝ) :=
  ∀ s t p d, a s = some (p,d) → Exterior p s t → Recorded p s t d → W s = W t

def Position (k : ℕ) := Option ((Fin 31 ↪ Fin (2^k-1)) × Bool)

def actualPosition (a : Branch k) (s : Sample k) : Position k :=
  (a s).map fun z => (z.1.site s,z.2)

theorem positioned {p : Slot k} {d : Bool} {s : Sample k} {e : Fin 31 ↪ Fin (2^k-1)}
    (q : a s = some (p,d)) (h : e = p.site s) :
    actualPosition a s = some (e,d) := by rw [actualPosition,q,h]; rfl

theorem recover {d : Bool} {s : Sample k} {e : Fin 31 ↪ Fin (2^k-1)}
    (h : actualPosition a s = some (e,d)) :
    ∃ p, a s = some (p,d) ∧ e = p.site s := by
  unfold actualPosition at h
  cases hit : a s with
  | none => rw [hit] at h; contradiction
  | some r =>
    obtain ⟨p,z⟩ := r
    rw [hit] at h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨p,rfl,rfl⟩

theorem located {W : Sample k → ℝ} (A : Predictable a) (m : Priceable a W)
    (e : Fin 31 ↪ Fin (2^k-1)) (d : Bool) (s t : Sample k)
    (eq : ∀ j, j ∉ Set.range e → s j = t j)
    (seen : observed d (compress e s) = observed d (compress e t))
    (hit : actualPosition a s = some (e,d)) :
    actualPosition a t = some (e,d) ∧ W s = W t := by
  obtain ⟨p,z,rfl⟩ := recover hit
  have same := book (p:=p) eq (d:=d) seen (A.enabled s p d z)
  exact ⟨positioned ((A.stable _ _ same).symm.trans z) (same.places p),m s t p d z eq seen⟩

theorem local_weight {F : Reading} {W : Sample k → ℝ} (A : Predictable a)
    (m : Priceable a W) (u : BalancedTest F) (r : Position k) :
    ∑ s, (if actualPosition a s = r then sample a F s * W s else 0) = 0 := by
  cases r with
  | none =>
    apply sum_eq_zero
    intro s _
    cases h : a s <;> simp [actualPosition,sample,h]
  | some r =>
    obtain ⟨e,d⟩ := r
    let V := fun s => if actualPosition a s = some (e,d) then W s else 0
    have stable : Posterior.Exact.Transfer31.Stable e (observed d) V := by
      intro s t eq seen
      by_cases h : actualPosition a s = some (e,d)
      · obtain ⟨j,f⟩ := located A m e d s t eq seen h
        simp [V,h,j,f]
      · have j : actualPosition a t ≠ some (e,d) :=
          fun z => h (located A m e d t s (fun _ hj => (eq _ hj).symm) seen.symm z).1
        simp [V,h,j]
    refine Eq.trans (sum_congr rfl ?_) ((u d).transfer e V stable)
    intro s _
    by_cases h : actualPosition a s = some (e,d)
    · obtain ⟨p,z,eq⟩ := recover h
      simp only [V,ite_eq_left h,sample,z]
      rw [Slot.ranks,eq]
    · simp only [V,ite_eq_right h,mul_zero]

theorem substitution {F : Reading} {W : Sample k → ℝ} (A : Predictable a)
    (m : Priceable a W) (u : BalancedTest F) : ∑ s, sample a F s * W s = 0 := by
  have g := sum_fiberwise_of_maps_to (s:=univ)
      (t:=univ.image (actualPosition a)) (fun _ => mem_image_of_mem (actualPosition a))
      (fun s => sample a F s * W s)
  rw [← g]
  apply sum_eq_zero
  intro r _
  rw [sum_filter]
  exact local_weight A m u r

end
end HeapBounds.HeldSites.Calendar
#print axioms HeapBounds.HeldSites.Calendar.substitution
