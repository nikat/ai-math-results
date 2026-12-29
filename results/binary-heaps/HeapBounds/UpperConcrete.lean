import HeapBounds.LowerBoundary
import HeapBounds.UpperDriver

/-! Concrete implementations of the three finite upper layers and their
shared boundary, preserving the exact visit prices in an ambient forest. -/
namespace HeapBounds.Upper
open Shuffle Shuffle.Early Seven EarlyProgram MarkedBuild Finset
open HeldVisit.Posterior Truncation.Concrete
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option Elab.async false


namespace Realization
set_option pp.maxSteps 2500

def sevenLabels : Device seven := Base.model.up (by decide)
def sevenCode : sevenLabels.Program := Base.model.build (by decide) Base.driver
theorem seven_ok : sevenLabels.Valid sevenCode := Base.valid.step (by decide)

def fifteenLabels : Device fifteen := sevenLabels.up (by decide)
def fifteenCode : fifteenLabels.Program := sevenLabels.build (by decide) sevenCode
theorem fifteen_ok : fifteenLabels.Valid fifteenCode := seven_ok.step (by decide)

def thirtyOneLabels : Device thirtyOne := fifteenLabels.up (by decide)
def thirtyOneCode : thirtyOneLabels.Program := fifteenLabels.build (by decide) fifteenCode
theorem thirtyOne_ok : thirtyOneLabels.Valid thirtyOneCode := fifteen_ok.step (by decide)

def unsealedLabels : Device unsealed := thirtyOneLabels.up (by decide)
def unsealedCode : unsealedLabels.Program := thirtyOneLabels.build (by decide) thirtyOneCode
theorem unsealed_ok : unsealedLabels.Valid unsealedCode := thirtyOne_ok.step (by decide)


def labels5 : Layout layer5 := unsealedLabels.sealed
def program5 : labels5.Driver := unsealedLabels.driver unsealedCode
theorem e5 : IsEmpty layer5.Pending := ⟨fun x => Empty.elim x⟩
theorem sound5 : labels5.Sound e5 program5 := unsealed_ok.seal

def labels6 : Layout layer6 := labels5.next e5
def program6 : labels6.Driver := labels5.climb e5 program5
theorem e6 : IsEmpty layer6.Pending := ⟨fun x => Empty.elim x⟩
theorem sound6 : labels6.Sound e6 program6 := sound5.raised

def labels7 : Layout layer7 := labels6.next e6
def program7 : labels7.Driver := labels6.climb e6 program6
theorem e7 : IsEmpty layer7.Pending := ⟨fun x => Empty.elim x⟩
theorem sound7 : labels7.Sound e7 program7 := sound6.raised

def labels8 : Layout layer8 := labels7.next e7
def program8 : labels8.Driver := labels7.climb e7 program7
theorem e8 : IsEmpty layer8.Pending := ⟨fun x => Empty.elim x⟩
theorem sound8 : labels8.Sound e8 program8 := sound7.raised

end Realization

#print axioms Realization.sound8

end
end HeapBounds.Upper
