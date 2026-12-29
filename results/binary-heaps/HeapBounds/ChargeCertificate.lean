import HeapBounds.ChargeBase
import HeapBounds.ChargeAdaptive
import HeapBounds.ChargeMerges
import HeapBounds.ChargeFirst

/-!
# From the unrounded inputs to the four charge lists

The 1,492 tests use signed cross multiplication. The computation
also handles the two constant terms and the permutation of each
height-five grid. The semantic obligations concern the unweighted
word prices, the prefix expansions and the routing grids.
-/

namespace HeapBounds.TermCheck.Payload
open Pricing Truncation Routing Sparse

structure Reductions (p : Kernels) where
  g6 : Plan p.g6 (y/128) 5891436697810
  g7 : Plan p.g7 (q7/256) 598146373070
  g8 : Plan p.g8 (q8/512) 1712647772979
  j6 : Plan p.j6 (scale6*accept6) 1410958453623
  j7 : Plan p.j7 scale7 415861237657
  j8 : Plan p.j8 scale8 406419264455

/-- The word labels keep multipliers apart from endpoint prices.
The two data sets on the lower grid are in the original evaluation
order. The empty first-visit word has no price change. -/
structure Realizes (p : Kernels) (r : Reductions p) : Prop where
  empty : p.firstFive.after.total [] = p.firstFive.before.total []
  ordinary : ∀ e ∈ baseData5, p.ordinary.total e.word = e.first.real
  adaptive : ∀ e ∈ adaptiveData5, e.word ≠ [] →
    p.firstFive.after.total e.word = e.first.real ∧
    p.firstFive.before.total e.word = e.control.real
  merges : (labels r.g6 ++ labels r.g7 ++ labels r.g8).Perm (mergesBlocks.flatMap Block.labels)
  visits : (labels r.j6 ++ labels r.j7 ++ labels r.j8).Perm (firstBlocks.flatMap Block.labels)

noncomputable def Realizes.calculations {p : Kernels} {r : Reductions p}
    (h : Realizes p r) (ordinary : (sparseRun 5 14).Perm baseTable)
    (adaptive : (sparseRun 5 13).Perm adaptiveTable) : Calculations p where
  g6 := r.g6
  g7 := r.g7
  g8 := r.g8
  j6 := r.j6
  j7 := r.j7
  j8 := r.j8
  empty := h.empty
  base := base_match p.ordinary ordinary h.ordinary
  atFive := adaptive_match p.firstFive adaptive h.adaptive
  guards := upper r.g6 r.g7 r.g8 merges_check h.merges
  visits := upper r.j6 r.j7 r.j8 first_check h.visits

theorem counts : baseData5.length + 2 = 272 ∧
    (adaptiveData5.flatMap Call.changed).length = 630 ∧
    (mergesBlocks.flatMap Block.terms).length = 363 ∧
    (firstBlocks.flatMap Block.terms).length = 227 := by
  decide +kernel

end HeapBounds.TermCheck.Payload

#print axioms HeapBounds.TermCheck.Payload.counts
#print axioms HeapBounds.TermCheck.Payload.Realizes.calculations
