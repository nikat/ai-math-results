import ClockSpectra.Pump
import ClockSpectra.PruneParity

/-! Growth certificates and parity exclusions for the irreducible list. -/
namespace ClockSpectra.Pump
open Profile
abbrev Triple := W × W × W
def table (t : Triple) : Rules
  | 0 => t.1
  | 1 => t.2.1
  | 2 => t.2.2

def raw (P : Rules) : Triple := (P 0,P 1,P 2)
theorem raw_spec (P : Rules) : table (raw P) = P := by
  funext i
  match i with
  | 0 | 1 | 2 => rfl

def growthTest (p : Triple × ProofData) := test (table p.1) p.2
def parityCheck (t : Triple) := Prune.parityTest (table t)
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

def growth0 : List (Triple × ProofData) := [
  (([1,1],[2],[0,1,2]),⟨false,[0],[false,false,false],4⟩),
  (([1,1],[2],[0,2,1]),⟨false,[0],[false,false,false],8⟩),
  (([1,1],[2],[1,0,2]),⟨false,[1],[false,false],4⟩),
  (([1,1],[2],[1,2,0]),⟨false,[1],[false,false,true,true,true],15⟩),
  (([1,1],[2],[2,0,1]),⟨false,[1],[false,false,false,false,false,false,true],5⟩),
  (([1,1],[2],[2,1,0]),⟨false,[2],[false,false,false,false,true],4⟩),
  (([1,1],[2],[0,1,1,1]),⟨true,[2],[false,false,false,true],4⟩),
  (([1,1],[2],[1,0,1,1]),⟨false,[1],[false,false,false,false,false,false,true],6⟩)]
theorem growth0_ok : growth0.all growthTest = true := by decide +kernel

def growth1 : List (Triple × ProofData) := [
  (([1,1],[2],[1,1,0,1]),⟨false,[1],[false,false],3⟩),
  (([1,1],[2],[1,1,1,0]),⟨false,[2],[false,false,false,true],4⟩),
  (([1,1],[2],[0,0,0,1]),⟨false,[1],[false,false,false,false,false,true],3⟩),
  (([1,1],[2],[0,0,1,0]),⟨false,[0],[false,false,false],2⟩),
  (([1,1],[2],[0,1,0,0]),⟨true,[0],[false,false,false],2⟩),
  (([1,1],[2],[1,0,0,0]),⟨false,[1],[false,false],5⟩),
  (([0,1],[2],[0,1,2]),⟨true,[2],[false],1⟩),
  (([0,1],[2],[0,2,1]),⟨false,[2],[false,false,false,true],6⟩)]
theorem growth1_ok : growth1.all growthTest = true := by decide +kernel

def growth2 : List (Triple × ProofData) := [
  (([0,1],[2],[1,0,2]),⟨false,[1],[false,false],4⟩),
  (([0,1],[2],[1,2,0]),⟨false,[1],[false,false,false,false,true,true,true],16⟩),
  (([0,1],[2],[2,1,0]),⟨false,[2],[false,false,false,false,true],3⟩),
  (([1,0],[2],[0,1,2]),⟨false,[0],[false,false,false],4⟩),
  (([1,0],[2],[0,2,1]),⟨true,[1],[false,false,false,false,true,true,true],16⟩),
  (([1,0],[2],[1,2,0]),⟨false,[1],[false,false],2⟩),
  (([1,0],[2],[2,0,1]),⟨true,[1],[false,false],4⟩),
  (([1,0],[2],[2,1,0]),⟨false,[2],[false],1⟩)]
theorem growth2_ok : growth2.all growthTest = true := by decide +kernel

def growth3 : List (Triple × ProofData) := [
  (([0,1],[2],[0,0,1,1]),⟨false,[2],[false,false,false,true],3⟩),
  (([0,1],[2],[0,1,1,0]),⟨false,[2],[false,false,false,true,true,true],2⟩),
  (([0,1],[2],[1,1,0,0]),⟨false,[1],[false,false],3⟩),
  (([1,0],[2],[0,0,1,1]),⟨false,[0],[false,false,false],8⟩),
  (([1,0],[2],[0,1,1,0]),⟨false,[2],[false,true],1⟩),
  (([1,0],[2],[1,1,0,0]),⟨false,[2],[false,true],1⟩),
  (([1],[2,2],[0,0,2]),⟨false,[0],[false,false,false],3⟩),
  (([1],[2,2],[2,0,0]),⟨false,[1],[false,false,false,false,false,false,true],6⟩)]
theorem growth3_ok : growth3.all growthTest = true := by decide +kernel

def growth4 : List (Triple × ProofData) := [
  (([1],[1,2],[0,0,2]),⟨false,[0],[false,false,false,true],4⟩),
  (([1],[2,1],[2,0,0]),⟨false,[1],[false,false,false,false,true],9⟩),
  (([1],[0,0,2],[1,2]),⟨false,[0],[false,false],2⟩),
  (([1],[0,0,2],[2,1]),⟨false,[1],[false,false,false,false,false,true],6⟩),
  (([1],[2,0,0],[1,2]),⟨false,[1],[false,false,false,false,false,false,true],24⟩),
  (([1],[2,0,0],[2,1]),⟨false,[2],[false,false,false,false,false,true],5⟩),
  (([1],[0,0,2],[0,0,0,0]),⟨false,[1],[false,false,false,false,true],3⟩),
  (([1],[2,0,0],[0,0,0,0]),⟨false,[0],[false,false,false],4⟩)]
theorem growth4_ok : growth4.all growthTest = true := by decide +kernel

def growth5 : List (Triple × ProofData) := [
  (([1],[0,2],[0,1,2]),⟨false,[1],[false,true,false,true],4⟩),
  (([1],[0,2],[0,2,1]),⟨false,[0],[false,false,true],12⟩),
  (([1],[0,2],[1,2,0]),⟨false,[1],[false,false,false,true,true],24⟩),
  (([1],[0,2],[2,0,1]),⟨false,[2],[false],4⟩),
  (([1],[0,2],[2,1,0]),⟨false,[2],[false,false,false,true,true],5⟩),
  (([1],[2,0],[0,1,2]),⟨false,[0],[false,false,false],12⟩),
  (([1],[2,0],[0,2,1]),⟨false,[0],[false,false,false,true],18⟩),
  (([1],[2,0],[1,0,2]),⟨false,[1],[false,false],5⟩)]
theorem growth5_ok : growth5.all growthTest = true := by decide +kernel

def growth6 : List (Triple × ProofData) := [
  (([1],[2,0],[1,2,0]),⟨false,[1],[false,false,true],8⟩),
  (([1],[2,0],[2,1,0]),⟨false,[2],[false,false,true],5⟩),
  (([1],[0,2],[0,0,1,1]),⟨false,[0,0,1,1],[false,false,false,true,true],26⟩),
  (([1],[0,2],[0,1,1,0]),⟨false,[0],[false,false,true,true,true],27⟩),
  (([1],[0,2],[1,1,0,0]),⟨false,[0],[false,false,true,false,true,true],15⟩),
  (([1],[2,0],[0,0,1,1]),⟨false,[0],[false,false,false,true,true],11⟩),
  (([1],[2,0],[0,1,1,0]),⟨false,[2],[false,false,true,true],5⟩),
  (([1],[2,0],[1,1,0,0]),⟨false,[1],[false,false],7⟩)]
theorem growth6_ok : growth6.all growthTest = true := by decide +kernel

def growth7 : List (Triple × ProofData) := [
  (([1],[0,2],[0,0,0,0,1]),⟨false,[0,0,0,0,1],[false,true,true],9⟩),
  (([1],[0,2],[0,0,0,1,0]),⟨false,[1],[false,true,true],19⟩),
  (([1],[0,2],[0,1,0,0,0]),⟨false,[0],[false,false,true],17⟩),
  (([1],[0,2],[1,0,0,0,0]),⟨true,[0],[false,false,false],7⟩),
  (([1],[2,0],[0,0,0,0,1]),⟨false,[0],[false,false,false],7⟩),
  (([1],[2,0],[0,0,0,1,0]),⟨false,[0],[false,false,false],5⟩),
  (([1],[2,0],[0,1,0,0,0]),⟨false,[0],[false,false,false],15⟩),
  (([1],[2,0],[1,0,0,0,0]),⟨false,[2],[false,false,false,true,true],8⟩)]
theorem growth7_ok : growth7.all growthTest = true := by decide +kernel

def growth8 : List (Triple × ProofData) := [
  (([1],[2],[0,0,1,2]),⟨false,[1],[false,false,true],3⟩),
  (([1],[2],[0,0,2,1]),⟨false,[1],[false,false,false,true,true,true],6⟩),
  (([1],[2],[0,1,0,2]),⟨false,[2],[false,true],2⟩),
  (([1],[2],[0,1,2,0]),⟨false,[1],[false,false,false,true],4⟩),
  (([1],[2],[0,2,0,1]),⟨false,[2],[false,true,false,true],7⟩),
  (([1],[2],[0,2,1,0]),⟨false,[0],[false,false,false,true],5⟩),
  (([1],[2],[1,0,2,0]),⟨false,[2],[false,false,false,false,true],12⟩),
  (([1],[2],[1,2,0,0]),⟨true,[1],[false,false,false,true,true,true],6⟩)]
theorem growth8_ok : growth8.all growthTest = true := by decide +kernel

def growth9 : List (Triple × ProofData) := [
  (([1],[2],[2,0,1,0]),⟨false,[2],[false,false,false,true,false,false],22⟩),
  (([1],[2],[2,1,0,0]),⟨true,[1],[false,false,true],3⟩),
  (([1],[2],[0,0,0,1,0,1]),⟨false,[1],[false,false,false,true,false,true],5⟩),
  (([1],[2],[0,0,0,1,1,0]),⟨false,[0],[false,false,false],7⟩),
  (([1],[2],[0,0,1,0,0,1]),⟨true,[1],[false,false],7⟩),
  (([1],[2],[0,0,1,0,1,0]),⟨false,[0],[false,false,false,false,true],5⟩),
  (([1],[2],[0,1,0,0,0,1]),⟨false,[2],[false,true,false,true,true],28⟩),
  (([1],[2],[0,1,0,1,0,0]),⟨true,[0],[false,false,false,false,true],5⟩)]
theorem growth9_ok : growth9.all growthTest = true := by decide +kernel

def growth10 : List (Triple × ProofData) := [
  (([1],[2],[0,1,1,0,0,0]),⟨true,[0],[false,false,false],7⟩),
  (([1],[2],[1,0,0,0,1,0]),⟨false,[1],[false,false],4⟩),
  (([1],[2],[1,0,0,1,0,0]),⟨false,[1],[false,false],7⟩),
  (([1],[2],[1,0,1,0,0,0]),⟨true,[1],[false,false,false,true,false,true],5⟩),
  (([2],[0,2],[0,1,1]),⟨false,[0],[false,false,false,false,true],11⟩),
  (([2],[0,2],[1,0,1]),⟨false,[1],[false,false,false,false,true],12⟩),
  (([2],[2,0],[1,0,1]),⟨false,[1],[false,false,false,false,false,true,true],23⟩),
  (([2],[2,0],[1,1,0]),⟨false,[1],[false,false],4⟩)]
theorem growth10_ok : growth10.all growthTest = true := by decide +kernel

def growth := growth0 ++ growth1 ++ growth2 ++ growth3 ++ growth4 ++ growth5 ++ growth6 ++ growth7 ++ growth8 ++ growth9 ++ growth10
theorem growth_ok : growth.all growthTest = true := by
  simp only [growth, List.all_append, growth0_ok, growth1_ok, growth2_ok, growth3_ok, growth4_ok, growth5_ok, growth6_ok, growth7_ok, growth8_ok, growth9_ok, growth10_ok, Bool.and_true]

def parityCases0 : List (Triple) := [
  ([2],[2],[0,1,2]),
  ([2],[2],[0,2,1]),
  ([2],[2],[2,0,1]),
  ([0,1],[2],[0,1,1,1]),
  ([0,1],[2],[1,0,1,1]),
  ([0,1],[2],[1,1,0,1]),
  ([0,1],[2],[1,1,1,0]),
  ([1,0],[2],[0,1,1,1]),
  ([1,0],[2],[1,0,1,1]),
  ([1,0],[2],[1,1,0,1]),
  ([1,0],[2],[1,1,1,0]),
  ([0,1],[2],[0,0,2])]
theorem parityCases0_ok : parityCases0.all parityCheck = true := by decide +kernel

def parityCases1 : List (Triple) := [
  ([0,1],[2],[0,2,0]),
  ([0,1],[2],[2,0,0]),
  ([1,0],[2],[0,0,2]),
  ([1,0],[2],[0,2,0]),
  ([1,0],[2],[2,0,0]),
  ([0,1],[2],[0,0,0,1]),
  ([0,1],[2],[0,0,1,0]),
  ([0,1],[2],[0,1,0,0]),
  ([0,1],[2],[1,0,0,0]),
  ([1,0],[2],[0,0,0,1]),
  ([1,0],[2],[0,0,1,0]),
  ([1,0],[2],[0,1,0,0])]
theorem parityCases1_ok : parityCases1.all parityCheck = true := by decide +kernel

def parityCases2 : List (Triple) := [
  ([1,0],[2],[1,0,0,0]),
  ([1],[1,2],[0,0,1]),
  ([1],[1,2],[0,1,0]),
  ([1],[1,2],[1,0,0]),
  ([1],[2,1],[0,0,1]),
  ([1],[2,1],[0,1,0]),
  ([1],[2,1],[1,0,0]),
  ([1],[0,0,2],[0,0,2]),
  ([1],[0,0,2],[0,2,0]),
  ([1],[0,0,2],[2,0,0]),
  ([1],[0,2,0],[0,0,2]),
  ([1],[0,2,0],[0,2,0])]
theorem parityCases2_ok : parityCases2.all parityCheck = true := by decide +kernel

def parityCases3 : List (Triple) := [
  ([1],[0,2,0],[2,0,0]),
  ([1],[2,0,0],[0,0,2]),
  ([1],[2,0,0],[0,2,0]),
  ([1],[2,0,0],[2,0,0]),
  ([1],[0,0,2],[0,0,1]),
  ([1],[0,0,2],[0,1,0]),
  ([1],[0,0,2],[1,0,0]),
  ([1],[0,2,0],[0,0,1]),
  ([1],[0,2,0],[0,1,0]),
  ([1],[0,2,0],[1,0,0]),
  ([1],[2,0,0],[0,0,1]),
  ([1],[2,0,0],[0,1,0])]
theorem parityCases3_ok : parityCases3.all parityCheck = true := by decide +kernel

def parityCases4 : List (Triple) := [
  ([1],[2,0,0],[1,0,0]),
  ([1],[0,2],[0,0,0,2]),
  ([1],[0,2],[0,0,2,0]),
  ([1],[0,2],[0,2,0,0]),
  ([1],[0,2],[2,0,0,0]),
  ([1],[2,0],[0,0,0,2]),
  ([1],[2,0],[0,0,2,0]),
  ([1],[2,0],[0,2,0,0]),
  ([1],[2,0],[2,0,0,0]),
  ([1],[2],[0,0,1,1,1]),
  ([1],[2],[0,1,0,1,1]),
  ([1],[2],[0,1,1,0,1])]
theorem parityCases4_ok : parityCases4.all parityCheck = true := by decide +kernel

def parityCases5 : List (Triple) := [
  ([1],[2],[0,1,1,1,0]),
  ([1],[2],[1,0,0,1,1]),
  ([1],[2],[1,0,1,0,1]),
  ([1],[2],[1,0,1,1,0]),
  ([1],[2],[1,1,0,0,1]),
  ([1],[2],[1,1,0,1,0]),
  ([1],[2],[1,1,1,0,0]),
  ([1],[2],[0,0,0,0,2]),
  ([1],[2],[0,0,0,2,0]),
  ([1],[2],[0,0,2,0,0]),
  ([1],[2],[0,2,0,0,0]),
  ([1],[2],[2,0,0,0,0])]
theorem parityCases5_ok : parityCases5.all parityCheck = true := by decide +kernel

def parityCases6 : List (Triple) := [
  ([1],[2],[0,0,0,0,0,0,1]),
  ([1],[2],[0,0,0,0,0,1,0]),
  ([1],[2],[0,0,0,0,1,0,0]),
  ([1],[2],[0,0,0,1,0,0,0]),
  ([1],[2],[0,0,1,0,0,0,0]),
  ([1],[2],[0,1,0,0,0,0,0]),
  ([1],[2],[1,0,0,0,0,0,0]),
  ([2],[0,0,0],[0,1,1]),
  ([2],[0,0,0],[1,0,1]),
  ([2],[0,0,0],[1,1,0])]
theorem parityCases6_ok : parityCases6.all parityCheck = true := by decide +kernel

def parityCases := parityCases0 ++ parityCases1 ++ parityCases2 ++ parityCases3 ++ parityCases4 ++ parityCases5 ++ parityCases6
theorem parityCases_ok : parityCases.all parityCheck = true := by
  simp only [parityCases, List.all_append, parityCases0_ok, parityCases1_ok, parityCases2_ok, parityCases3_ok, parityCases4_ok, parityCases5_ok, parityCases6_ok, Bool.and_true]

end ClockSpectra.Pump
