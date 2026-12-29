import HeapBounds.RoutedLower

/-! The six changes at 127, 255 and 511 keys. The frequencies
are normalized per input position, with the probability of taking
the guarded branch included. Only two marginals are required. -/
namespace HeapBounds.Inventory.Routed
open Truncation Truncation.Routing Truncation.Concrete Filter Finset
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000
set_option Elab.async false


open Boundary Pricing
open scoped Classical
set_option linter.concreteInstances false

local instance c5 : Fintype layer5.Known := @Fintype.ofFinite _
  (Level.Alphabet.known (a:=layer5) (self:=a63))
local instance c6 : Fintype layer6.Known := @Fintype.ofFinite _
  (Level.Alphabet.known (a:=layer6) (self:=a127))
local instance c7 : Fintype layer7.Known := @Fintype.ofFinite _
  (Level.Alphabet.known (a:=layer7) (self:=a255))

def at6 := pay (k:=6) layer5 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
def at7 := pay (k:=7) layer6 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
def at8 := pay (k:=8) layer7 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])

structure Changes (L : ℕ → Ledger) where
  g6 : Joint layer5.Known
  g7 : Joint layer6.Known
  g8 : Joint layer7.Known
  j6 : Joint layer5.Known
  j7 : Joint layer6.Known
  j8 : Joint layer7.Known
  mg6 : Marginals g6 guard6 (y/128)
  mg7 : Marginals g7 guard7 (q7/256)
  mg8 : Marginals g8 guard8 (q8/512)
  mj6 : Marginals j6 first6 (scale6*accept6)
  mj7 : Marginals j7 first7 scale7
  mj8 : Marginals j8 first8 scale8
  fg6 : ∀ᶠ k in atTop, (L k).g6 = bill g6 (at6 .formation) k
  fg7 : ∀ᶠ k in atTop, (L k).g7 = bill g7 (at7 .formation) k
  fg8 : ∀ᶠ k in atTop, (L k).g8 = bill g8 (at8 .formation) k
  fj6 : ∀ᶠ k in atTop, (L k).a6 = bill j6 (at6 .firstVisit) k
  fj7 : ∀ᶠ k in atTop, (L k).a7 = bill j7 (at7 .firstVisit) k
  fj8 : ∀ᶠ k in atTop, (L k).a8 = bill j8 (at8 .firstVisit) k

open Lower.ThirtyOne

def build {L : ℕ → Ledger} (programs : ∀ k ≥ 9, ∃ r : Run k, r.ledger = L k)
    (P : Pools) (h : Score.Steps P) (c : Inventory.Count)
    (form : Score.Adjusted c predicted63)
    (startLaw : Initial (fun k => (L k).base - avg (c k) / 64) (fun k => (L k).a5))
    (s : Changes L) : LowerRun L kernels where
  runs := programs
  pools := P
  steps := h
  charge := c
  formation := form
  rest := startLaw.ordinaryMix
  firstFive := startLaw.firstMix
  g6 := guardMix (k:=6) layer5 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .formation (by decide) (by decide) default63 _ _ _ s.mg6 _ _ s.fg6
  g7 := guardMix (k:=7) layer6 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .formation (by decide) (by decide) default127 _ _ _ s.mg7 _ _ s.fg7
  g8 := guardMix (k:=8) layer7 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .formation (by decide) (by decide) default255 _ _ _ s.mg8 _ _ s.fg8
  j6 := guardMix (k:=6) layer5 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .firstVisit (by decide) (by decide) default63 _ _ _ s.mj6 _ _ s.fj6
  j7 := guardMix (k:=7) layer6 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .firstVisit (by decide) (by decide) default127 _ _ _ s.mj7 _ _ s.fj7
  j8 := guardMix (k:=8) layer7 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .firstVisit (by decide) (by decide) default255 _ _ _ s.mj8 _ _ s.fj8

end
end HeapBounds.Inventory.Routed

#print axioms HeapBounds.Inventory.Routed.build
