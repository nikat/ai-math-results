import HeapBounds.PartnerPrices
import HeapBounds.LocalAverage

/-!
# Conditional substitution with a weight from the enclosing array

For a fixed set of 31 positions, weights may use the entire exterior
and the transcript preceding the insertion. No independence between
the selected coordinates and the rest of the permutation is assumed.
-/
namespace HeapBounds.HeldVisit.Posterior
open HeapBounds.Shuffle HeapBounds.Shuffle.Early HeapBounds.Seven
open HeapBounds.EarlyProgram HeapBounds.MarkedBuild Finset
open HeapBounds.Truncation.Concrete
open scoped Classical
noncomputable section
namespace Exact
open HeapBounds.OrdinaryFifteen (down7 put7)
open Encoding
open Boundary (u d)
open HeapBounds.Truncation.Concrete.Swap

namespace Transfer31

abbrev Statistic31 := Ranks 31 → ℝ

def Balanced (H : Ranks 31 → Log) (F : Statistic31) : Prop :=
  ∀ σ, (∑ τ with H τ = H σ, F τ) = 0

variable {H : Ranks 31 → Log} {F : Statistic31}

theorem Balanced.weights (m : Balanced H F) (W : Statistic31)
    (h : ∀ x y, H x = H y → W x = W y) : ∑ τ, F τ * W τ = 0 := by
  have split : (∑ l ∈ univ.image H, ∑ τ with H τ = l, F τ * W τ) =
      ∑ τ, F τ * W τ := sum_fiberwise_of_maps_to (fun _ => mem_image_of_mem H) _
  rw [← split]
  apply sum_eq_zero
  intro l hl
  obtain ⟨σ,_,rfl⟩ := mem_image.mp hl
  rw [sum_congr rfl (fun τ ht => congrArg (F τ * ·) (h τ σ (mem_filter.mp ht).2)),
    ← sum_mul,m σ,zero_mul]

open Inventory.Lower (compress)

def Stable {n : ℕ} (e : Fin 31 ↪ Fin n) (H : Ranks 31 → Log) (W : Ranks n → ℝ) : Prop :=
  ∀ σ τ, (∀ j, j ∉ Set.range e → σ j = τ j) →
    H (compress e σ) = H (compress e τ) → W σ = W τ

theorem Balanced.transfer {n : ℕ} (m : Balanced H F) (e : Fin 31 ↪ Fin n)
    (W : Ranks n → ℝ) (h : Stable e H W) : ∑ σ, F (compress e σ) * W σ = 0 :=
  Inventory.Lower.local_average e H F m.weights W h

theorem sample_sum {s : Sample} (hs : s.Nonempty) (f : Statistic31) (p : ℝ)
    (e : (rankSet s hs).eval f = p) : ∑ τ ∈ s, (f τ - p) = 0 := by
  have nz : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hs).ne'
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,sub_eq_zero,mul_comm]
  exact (div_eq_iff nz).mp e

def held {i : Inventory31} (lab : i.labels.Perm (List.range 31))
    (f : Price) (τ : Ranks 31) : ℝ :=
  if i.picked (value τ) then
    ((actualRun lab τ).visitLog.length : ℝ) + f (read31 (actualRun lab τ).output)
      - (Boundary.Paid.charged (actualRun lab τ).staged.ready.code).price f
  else 0

theorem held_law {i : Inventory31} (lab : i.labels.Perm (List.range 31))
    {f : Price} (rel : Related r31.state f f) : Balanced (history i) (held lab f) := by
  intro σ
  obtain ⟨t,h,e,b,_⟩ := staged_build i (value σ) lab
  rw [histories e]
  have same (τ : Ranks 31) (ht : τ ∈ paths 31 (i.make stop) h) :
      i.picked (value τ) ↔ i.picked (value σ) := by
    rw [← chosen_pair i stop finish τ,← chosen_pair i stop finish σ,
      Policy.chosen_iff _ (replay_build lab e ht),Policy.chosen_iff _ e]
  by_cases pick : i.picked (value σ)
  · have m := selected lab e b pick rel
    rw [joint_actual] at m
    refine Eq.trans (sum_congr rfl ?_) (sample_sum _ _ _ m)
    intro τ ht
    rw [held,ite_eq_left ((same τ ht).mpr pick),stage_equal lab e ht]
  · apply sum_eq_zero
    intro τ ht
    exact ite_eq_right (mt (same τ ht).mp pick)

open Twin31 (Input)

def order (i : Input) (σ : Ranks 31) := trace (i.build stop) (value σ)

theorem events {i : Input} {t : Twin31.Pair} {h : Log} {σ : Ranks 31}
    (e : Executes i.build (value σ) h t) :
    (univ.filter fun τ => order i τ = order i σ) = paths 31 (i.build stop) h := by
  have eh : order i σ = h := trace_stop e (fun _ => .nil)
  ext τ
  rw [mem_filter,mem_paths,eh,and_iff_right (mem_univ _)]
  exact ⟨fun eq => by rw [← eq]; exact List.prefix_refl _,fun pf =>
    (full_trace (p := i.build stop) (u := value σ) (v := value τ)
      (show order i σ <+: order i τ by rw [eh]; exact pf)).1.symm.trans eh⟩

def ordinary {i : Input} (lab : i.keys.Perm (List.range 31)) (f : Price) (τ : Ranks 31) : ℝ :=
  let a := Twin31.run lab τ
  (a.postLog.length : ℝ) + f (read31 a.output) -
    (Boundary.Paid.pair a.stage.1.code a.stage.2.code).price f

theorem ordinary_law {i : Input} (lab : i.keys.Perm (List.range 31))
    {f : Price} (rel : Related r31.state f f) : Balanced (order i) (ordinary lab f) := by
  intro σ
  obtain ⟨t,h,e,b⟩ := Twin31.prepare (value σ) lab
  rw [events e]
  have m := Twin31.agrees lab e b rel
  rw [Twin31.joint_actual] at m
  refine Eq.trans (sum_congr rfl ?_) (sample_sum _ _ _ m)
  intro τ ht
  simp only [ordinary,Twin31.stages lab e ht]

end Transfer31
end Exact
end
end HeapBounds.HeldVisit.Posterior
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Transfer31.held_law
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Transfer31.ordinary_law
#print axioms HeapBounds.HeldVisit.Posterior.Exact.Transfer31.Balanced.transfer
