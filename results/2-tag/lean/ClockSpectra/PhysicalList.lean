import ClockSpectra.PhysicalTest
/-! Independently checked positive certificates on the irreducible list. -/
namespace ClockSpectra.Pump
open Window
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
def positiveCases0 : List (Positive) := [
  ⟨([2],[2],[0,1,1,1]),.III,[0,0],[([0,0],(false,one)),([2],(true,nul)),([0,1,1,1],(false,nul)),([],(false,nul)),([2,2],(false,nul))],⟨2,[0, 1]⟩,none⟩,
  ⟨([2],[2],[0,0,1,1]),.III,[0,0],[([0,0],(false,one)),([2],(true,nul)),([0,0,1,1],(false,nul)),([],(false,nul)),([2,2],(false,nul))],⟨2,[0, 1]⟩,none⟩,
  ⟨([2],[2],[0,1,0,1]),.III,[0,0],[([0,0],(false,one)),([2],(true,nul)),([0,1,0,1],(false,nul)),([],(false,nul)),([2,2],(false,nul))],⟨2,[0, 1]⟩,none⟩]
theorem positiveCases0_ok : positiveCases0.all Positive.check = true := by decide +kernel

def positiveCases1 : List (Positive) := [
  ⟨([2],[2],[0,1,1,0]),.III,[0,0],[([0,0],(false,one)),([2],(true,nul)),([0,1,1,0],(false,nul)),([],(false,nul)),([2,2],(false,nul))],⟨2,[0, 1]⟩,none⟩,
  ⟨([2],[2],[0,0,0,1]),.III,[0,0],[([0,0],(false,one)),([2],(true,nul)),([0,0,0,1],(false,nul)),([],(false,nul)),([2,2],(false,nul))],⟨2,[0, 1]⟩,none⟩,
  ⟨([2],[2],[0,0,1,0]),.III,[0,0],[([0,0],(false,one)),([2],(true,nul)),([0,0,1,0],(false,nul)),([],(false,nul)),([2,2],(false,nul))],⟨2,[0, 1]⟩,none⟩]
theorem positiveCases1_ok : positiveCases1.all Positive.check = true := by decide +kernel

def positiveCases2 : List (Positive) := [
  ⟨([2],[2],[0,1,0,0]),.III,[0,0],[([0,0],(false,one)),([2],(true,nul)),([0,1,0,0],(false,nul)),([],(false,nul)),([2,2],(false,nul))],⟨2,[0, 1]⟩,none⟩,
  ⟨([1,1],[2],[0,1,0,1]),.V,[0,0],[([0,0],(false,two)),([1,1],(false,one)),([2],(true,nul)),([0,1,0,1],(false,nul)),([],(false,nul)),([1,1,1,1],(false,nul)),([2,2],(false,nul))],⟨0,[0]⟩,none⟩,
  ⟨([1,1],[2],[1,0,1,0]),.V,[0,0],[([0,0],(false,two)),([1,1],(false,one)),([2],(true,nul)),([1,0,1,0],(false,nul)),([],(false,nul)),([2,2],(false,nul)),([1,1,1,1],(false,nul))],⟨0,[0]⟩,none⟩]
theorem positiveCases2_ok : positiveCases2.all Positive.check = true := by decide +kernel

def positiveCases3 : List (Positive) := [
  ⟨([1,1],[2],[0,0,0,0]),.V,[0,0],[([0,0],(false,two)),([1,1],(false,one)),([2],(true,nul)),([0,0,0,0],(false,nul)),([],(false,nul)),([1,1,1,1],(false,nul)),([2,2],(false,nul))],⟨0,[0]⟩,none⟩,
  ⟨([0,1],[2],[2,0,1]),.II,[0,2,2,2,1],[([0,2,2,2,1],(true,nul)),([0,1,2,0,1,2],(false,nul)),([2,0,1,2,0,1],(false,nul))],⟨3,[0, 3, 12, 15, 17, 18, 29, 30, 37, 38, 41, 42, 52, 55, 56, 59, 69, 70, 73, 74, 84, 87, 88, 91, 96, 99, 108, 111, 113, 114, 125, 126]⟩,none⟩,
  ⟨([1,0],[2],[1,0,2]),.II,[0,2,1,2,2],[([0,2,1,2,2],(true,nul)),([1,0,2,1,0,2],(false,nul)),([2,1,0,2,1,0],(false,nul))],⟨3,[0, 3, 12, 15, 17, 18, 29, 30, 37, 38, 41, 42, 52, 55, 56, 59, 69, 70, 73, 74, 84, 87, 88, 91, 96, 99, 108, 111, 113, 114, 125, 126]⟩,none⟩]
theorem positiveCases3_ok : positiveCases3.all Positive.check = true := by decide +kernel

def positiveCases4 : List (Positive) := [
  ⟨([0,1],[2],[0,1,0,1]),.III,[1,1],[([1,1],(false,one)),([2],(true,nul)),([0,1,0,1],(false,nul)),([],(false,nul)),([2,2],(false,nul))],⟨3,[0, 1, 24, 25, 46, 47, 58, 59, 66, 67, 86, 87, 108, 109, 116, 117]⟩,none⟩,
  ⟨([0,1],[2],[1,0,1,0]),.III,[1,1],[([1,1],(false,one)),([2],(true,nul)),([1,0,1,0],(false,nul)),([],(false,nul)),([2,2],(false,nul)),([0,1,0,1],(false,nul))],⟨3,[0, 1, 24, 25, 46, 47, 58, 59, 66, 67, 86, 87, 108, 109, 116, 117]⟩,none⟩,
  ⟨([1,0],[2],[0,1,0,1]),.III,[1,1],[([1,1],(false,one)),([2],(true,nul)),([0,1,0,1],(false,nul)),([],(false,nul)),([1,0,1,0],(false,nul)),([2,2],(false,nul))],⟨3,[0, 1, 20, 21, 34, 35, 58, 59, 78, 79, 86, 87, 108, 109, 120, 121]⟩,none⟩]
theorem positiveCases4_ok : positiveCases4.all Positive.check = true := by decide +kernel

def positiveCases5 : List (Positive) := [
  ⟨([1,0],[2],[1,0,1,0]),.III,[1,1],[([1,1],(false,one)),([2],(true,nul)),([1,0,1,0],(false,nul)),([],(false,nul)),([2,2],(false,nul))],⟨3,[0, 1, 20, 21, 34, 35, 58, 59, 78, 79, 86, 87, 108, 109, 120, 121]⟩,none⟩,
  ⟨([0,1],[2],[0,0,0,0]),.III,[1,1],[([1,1],(false,one)),([2],(true,nul)),([0,0,0,0],(false,nul)),([],(false,nul)),([0,1,0,1],(false,nul)),([2,2],(false,nul))],⟨3,[0, 1, 24, 25, 46, 47, 58, 59, 66, 67, 86, 87, 108, 109, 116, 117]⟩,none⟩,
  ⟨([1,0],[2],[0,0,0,0]),.III,[1,1],[([1,1],(false,one)),([2],(true,nul)),([0,0,0,0],(false,nul)),([],(false,nul)),([1,0,1,0],(false,nul)),([2,2],(false,nul))],⟨3,[0, 1, 20, 21, 34, 35, 58, 59, 78, 79, 86, 87, 108, 109, 120, 121]⟩,none⟩]
theorem positiveCases5_ok : positiveCases5.all Positive.check = true := by decide +kernel

def positiveCases6 : List (Positive) := [
  ⟨([1],[2,2],[0,0,0,0]),.III,[0,0],[([0,0],(false,one)),([1],(true,nul)),([2,2],(false,nul)),([],(false,nul)),([0,0,0,0],(false,nul)),([1,1],(false,nul))],⟨2,[0, 1]⟩,none⟩,
  ⟨([1],[1,2],[0,0,0,0]),.III,[0,0],[([0,0],(false,one)),([1],(true,nul)),([1,2],(false,nul)),([],(false,nul)),([0,0,0,0],(false,nul)),([1,1],(false,nul))],⟨2,[0, 1]⟩,none⟩,
  ⟨([1],[2,1],[0,0,0,0]),.III,[0,0],[([0,0],(false,one)),([1],(true,nul)),([2,1],(false,nul)),([],(false,nul)),([0,0,0,0],(false,nul)),([1,1],(false,nul))],⟨2,[0, 1]⟩,none⟩]
theorem positiveCases6_ok : positiveCases6.all Positive.check = true := by decide +kernel

def positiveCases7 : List (Positive) := [
  ⟨([1],[0,0,2],[1,1]),.II,[0,1,0,1,2],[([0,1,0,1,2],(true,nul)),([1,1,1,1],(false,nul)),([0,0,2,0,0,2],(false,nul))],⟨3,[0, 3, 12, 15, 17, 18, 29, 30, 37, 38, 41, 42, 52, 55, 56, 59, 69, 70, 73, 74, 84, 87, 88, 91, 96, 99, 108, 111, 113, 114, 125, 126]⟩,none⟩,
  ⟨([1],[0,2,0],[1,1]),.VII,[1,1],[([1,1],(false,odd)),([0,2,0],(true,even))],⟨0,[0]⟩,none⟩,
  ⟨([1],[2,0,0],[1,1]),.II,[0,1,0,1,2],[([0,1,0,1,2],(true,nul)),([1,1,1,1],(false,nul)),([2,0,0,2,0,0],(false,nul))],⟨3,[0, 3, 12, 15, 17, 18, 29, 30, 37, 38, 41, 42, 52, 55, 56, 59, 69, 70, 73, 74, 84, 87, 88, 91, 96, 99, 108, 111, 113, 114, 125, 126]⟩,none⟩]
theorem positiveCases7_ok : positiveCases7.all Positive.check = true := by decide +kernel

def positiveCases8 : List (Positive) := [
  ⟨([1],[0,2],[1,0,2]),.II,[0,2,1,2,2],[([0,2,1,2,2],(true,nul)),([1,0,2,1,0,2],(false,nul)),([0,2,1,0,2,1],(false,nul))],⟨4,[0, 61, 216, 229, 3355, 3366, 3523, 3582, 4890, 4903, 5058, 5119, 7681, 7740, 7897, 7908, 24859, 24870, 25027, 25086, 27648, 27709, 27864, 27877, 29185, 29244, 29401, 29412, 32538, 32551, 32706, 32767]⟩,some ⟨true,4,[[1],[0,2],[1,0,2],[],[0,2,1,0,2],[1,0,2,1,0,2],[1,0,2,1],[0,2,1,0,2,1]],[[],[1,0,2,1,0,2]]⟩⟩,
  ⟨([1],[2,0],[2,0,1]),.II,[0,2,2,2,1],[([0,2,2,2,1],(true,nul)),([1,2,0,1,2,0],(false,nul)),([2,0,1,2,0,1],(false,nul))],⟨4,[0, 61, 216, 229, 3355, 3366, 3523, 3582, 4890, 4903, 5058, 5119, 7681, 7740, 7897, 7908, 24859, 24870, 25027, 25086, 27648, 27709, 27864, 27877, 29185, 29244, 29401, 29412, 32538, 32551, 32706, 32767]⟩,some ⟨false,4,[[1],[2,0],[2,0,1],[],[2,0,1,2,0],[2,0,1,2,0,1],[1,2,0,1],[1,2,0,1,2,0]],[[],[2,0,1,2,0,1]]⟩⟩,
  ⟨([1],[2],[0,0,0,0,0,0,0,0]),.V,[0,0,0,0],[([0,0,0,0],(false,two)),([1,1],(false,one)),([2],(true,nul)),([0,0,0,0,0,0,0,0],(false,nul)),([],(false,nul)),([1,1,1,1],(false,nul)),([2,2],(false,nul))],⟨0,[0]⟩,none⟩]
theorem positiveCases8_ok : positiveCases8.all Positive.check = true := by decide +kernel

def positiveCases := positiveCases0 ++ positiveCases1 ++ positiveCases2 ++ positiveCases3 ++ positiveCases4 ++ positiveCases5 ++ positiveCases6 ++ positiveCases7 ++ positiveCases8
theorem positiveCases_ok : positiveCases.all Positive.check = true := by
  simp only [positiveCases, List.all_append, positiveCases0_ok, positiveCases1_ok, positiveCases2_ok, positiveCases3_ok, positiveCases4_ok, positiveCases5_ok, positiveCases6_ok, positiveCases7_ok, positiveCases8_ok, Bool.and_true]

end ClockSpectra.Pump
