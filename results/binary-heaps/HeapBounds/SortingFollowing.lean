import HeapBounds.SortingUpdate
import HeapBounds.NavRule
import HeapBounds.PairingObserve
import HeapBounds.PairingAdvance

/-! The sample space always remains the initial permutation space.
The prefix cap, used only to give total functions on small heights,
is inactive whenever the input size satisfies the stage bound. -/
namespace HeapBounds.Upper.Wake.Rule
open Inventory Inventory.Lower Inventory.Lower.Sorting Inventory.Pairing
open Truncation Truncation.Concrete Transition Policy Filter
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 15000
set_option Elab.async false

variable {s : Shelf} [Fintype s.live.a.S] [LinearOrder s.live.a.S]
    (r : Rule s) (d : ℕ → ℕ) (rs : ℕ → List ℕ)
    (xs : ∀ k, Sample k → List (Row s (d k + 1)))
    (fallback : s.live.a.Next)


def tasks (k : ℕ) := r.p.task (d k)

def work (k : ℕ) (σ : Sample k) := r.jobs (d k) k (rs k) (xs k σ)

def readings (k : ℕ) (σ : Sample k) :=
  (r.tasks d k).marks (r.work d rs xs k σ) (value σ)

def following (k : ℕ) (σ : Sample k) :=
  ((r.work d rs xs k σ).map ((r.tasks d k).outcome (value σ))).map (r.p.output (d k))

def labels (k : ℕ) (σ : Sample k) :=
  ((r.readings d rs xs k σ).map (r.p.nextLabel r.o.up.normal fallback)).take (2^k/32)

theorem limit (k : ℕ) (σ : Sample k) :
    (r.labels d rs xs fallback k σ).length ≤ 2^k/32 := by
  simp [labels]

variable [Fintype s.live.a.Next] [LinearOrder s.live.a.Next]

def higher := Plan.higher (r.labels d rs xs fallback) (r.limit d rs xs fallback)

variable {k : ℕ} {σ : Sample k}
    (len : (r.work d rs xs k σ).length ≤ 2^k/32)

omit [Fintype s.live.a.Next] [LinearOrder s.live.a.Next] in
theorem reading_size :
    (r.readings d rs xs k σ).length = (r.work d rs xs k σ).length := by
  simp [readings,Task.marks]

include len in
omit [Fintype s.live.a.Next] [LinearOrder s.live.a.Next] in
theorem labels_eq :
    r.labels d rs xs fallback k σ =
      (r.readings d rs xs k σ).map (r.p.nextLabel r.o.up.normal fallback) := by
  unfold labels
  rw [List.take_of_length_le]
  rw [List.length_map,r.reading_size]
  exact len

include len in
theorem higher_ready :
    (r.higher d rs xs fallback).Ready k σ
      (Row.label (s:=s.next) r.o.up.normal fallback) (fun _ => true)
      (r.following d rs xs k σ) := by
  apply Plan.higher_ready
  rw [r.labels_eq d rs xs fallback len]
  unfold following readings Task.marks
  erw [List.map_map,List.map_map (l:=(r.work d rs xs k σ).map ((r.tasks d k).outcome (value σ)))
    (f:=(r.tasks d k).mark)]
  exact List.map_congr_left (fun y _ => r.p.mark_label _ _ _ y)

end
end HeapBounds.Upper.Wake.Rule

#print axioms HeapBounds.Upper.Wake.Rule.higher_ready
