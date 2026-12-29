import HeapBounds.PairingTriple
import HeapBounds.PairingFinal
import HeapBounds.NavLaunch
import HeapBounds.PhysicalStart
import HeapBounds.SortingCount5

/-! Concrete policies on the three successive live alphabets. -/
namespace HeapBounds.Inventory.Pairing
open Lower Lower.Sorting Truncation Truncation.Concrete Transition
open Boundary hiding u
open Pricing
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option Elab.async false
set_option linter.concreteInstances false
attribute [local instance] Routed.states
open Exposure Upper.Wake
open scoped Classical
attribute [local instance] s6 s7 Routed.c5 Routed.c6 Routed.c7
set_option pp.maxSteps 3500

open Upper HeldVisit.Physical HeldSites.Calendar Filter
namespace ConcreteRun

def first : Policy Shelf.base :=
  ⟨turn5,take5,accepted6,by decide,by norm_cast,paths5⟩

def second : Policy Shelf.base.next :=
  ⟨turn6,take6,fun _ => true,by decide,by norm_cast,paths6⟩

def third : Policy Shelf.base.next.next :=
  ⟨turn7,take7,fun _ => true,by decide,by norm_cast,paths7⟩

theorem c5 : first.Consistent o5 := ⟨turn5_ok,OrderLaw.at63,filter6⟩
theorem c6 : second.Consistent o6 := ⟨turn6_ok,use6,unrestricted o6⟩
theorem c7 : third.Consistent o7 := ⟨turn7_ok,use7,unrestricted o7⟩

def depth (k : ℕ) := k-9
def start (k : ℕ) := List.range (2^k/64 - 1)
def b5 (k : ℕ) := depth k + 2
def b6 (k : ℕ) := depth k + 1
def rest := Rule.dropRoots b5 start

local instance small : Fintype Lower.Sorting.State := alphabet
variable [LinearOrder Lower.Sorting.State] [LinearOrder layer5.S]
    [LinearOrder layer6.S] [LinearOrder layer7.S]

local instance live5 : Fintype Shelf.base.live.a.S := Routed.states
local instance live6 : Fintype Shelf.base.next.live.a.S := s6
local instance live7 : Fintype Shelf.base.next.next.live.a.S := s7
local instance ord5 : LinearOrder Shelf.base.live.a.S := inferInstanceAs (LinearOrder layer5.S)
local instance ord6 : LinearOrder Shelf.base.next.live.a.S := inferInstanceAs (LinearOrder layer6.S)
local instance ord7 : LinearOrder Shelf.base.next.next.live.a.S := inferInstanceAs (LinearOrder layer7.S)
local instance out5 : Fintype Shelf.base.live.a.Next := s6
local instance out6 : Fintype Shelf.base.next.live.a.Next := s7
local instance upper5 : LinearOrder Shelf.base.live.a.Next := inferInstanceAs (LinearOrder layer6.S)
local instance upper6 : LinearOrder Shelf.base.next.live.a.Next := inferInstanceAs (LinearOrder layer7.S)

def rows5 (k : ℕ) (σ : Sample k) := (outputs63 σ).map (row5 (b5 k+1))

def x5 : Rule Shelf.base :=
  ⟨first,initialPlan,o5,.inl default63,scoreX⟩

def x6 : Rule Shelf.base.next :=
  x5.supply b5 start rows5 (.inl default127) second

def rows6 := x5.following b5 start rows5

def x7 : Rule Shelf.base.next.next :=
  x6.supply b6 rest rows6 (.inl default255) third

def rows7 := x6.following b6 rest rows6

end ConcreteRun
end
end HeapBounds.Inventory.Pairing
#print axioms HeapBounds.Inventory.Pairing.ConcreteRun.x7
