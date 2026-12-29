import ClockSpectra.Batch

/-! Verified finite actions and closed witness graphs. The numbers encode
binary trees as in FiniteAction. Each proof rechecks both edges at every
state and the class-separating translations in the kernel. -/
namespace ClockSpectra.Profile
open Window

set_option maxRecDepth 12000
set_option maxHeartbeats 6000000

private def orbit0 : Orbit := ⟨0,[]⟩
private def b0_0 : Batch := [
  (⟨⟨false,[],[false,true]⟩,⟨true,[],[false,true]⟩⟩,.V,[([],nul),([false,true],one),([true,true],two),([true,false],both),([false,true,false,true],nul)]),
  (⟨⟨false,[],[false,true]⟩,⟨true,[false,true],[]⟩⟩,.VI,[([],nul),([true,false],one),([true,true],late),([false,true],flat),([false,true,false,true],nul)]),
  (⟨⟨true,[],[false,true]⟩,⟨false,[],[false,true]⟩⟩,.VI,[([],nul),([true,false],one),([false,false],late),([false,true],flat),([false,true,false,true],nul)]),
  (⟨⟨true,[],[false,true]⟩,⟨false,[false,true],[]⟩⟩,.V,[([],nul),([false,true],one),([false,false],two),([true,false],both),([false,true,false,true],nul)]),
  (⟨⟨false,[false,true],[]⟩,⟨true,[],[false,true]⟩⟩,.VI,[([],nul),([true,false],one),([true,true],late),([false,true],flat),([false,true,false,true],nul)]),
  (⟨⟨false,[false,true],[]⟩,⟨true,[false,true],[]⟩⟩,.V,[([],nul),([false,true],one),([true,true],two),([true,false],both),([false,true,false,true],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨false,[],[false,true]⟩⟩,.V,[([],nul),([false,true],one),([false,false],two),([true,false],both),([false,true,false,true],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨false,[false,true],[]⟩⟩,.VI,[([],nul),([true,false],one),([false,false],late),([false,true],flat),([false,true,false,true],nul)]),
  (⟨⟨false,[],[true,false]⟩,⟨true,[],[true,false]⟩⟩,.VI,[([],nul),([false,true],one),([true,true],late),([true,false],flat),([true,false,true,false],nul)]),
  (⟨⟨false,[],[true,false]⟩,⟨true,[true,false],[]⟩⟩,.V,[([],nul),([true,false],one),([true,true],two),([false,true],both),([true,false,true,false],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨false,[],[true,false]⟩⟩,.V,[([],nul),([true,false],one),([false,false],two),([false,true],both),([true,false,true,false],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨false,[true,false],[]⟩⟩,.VI,[([],nul),([false,true],one),([false,false],late),([true,false],flat),([true,false,true,false],nul)]),
  (⟨⟨false,[true,false],[]⟩,⟨true,[],[true,false]⟩⟩,.V,[([],nul),([true,false],one),([true,true],two),([false,true],both),([true,false,true,false],nul)]),
  (⟨⟨false,[true,false],[]⟩,⟨true,[true,false],[]⟩⟩,.VI,[([],nul),([false,true],one),([true,true],late),([true,false],flat),([true,false,true,false],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨false,[],[true,false]⟩⟩,.VI,[([],nul),([false,true],one),([false,false],late),([true,false],flat),([true,false,true,false],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨false,[true,false],[]⟩⟩,.V,[([],nul),([true,false],one),([false,false],two),([false,true],both),([true,false,true,false],nul)]),
  (⟨⟨true,[],[true]⟩,⟨true,[],[false,false,false,false]⟩⟩,.V,[([],nul),([true],one),([false,false],two),([false,false,true],both),([false,false,false,false],nul),([true,false,false,false,false],one),([true,true],nul),([false,false,false,false,true,true],nul),([true,true,false,false,false,false],nul)]),
  (⟨⟨true,[],[true]⟩,⟨true,[false,false],[false,false]⟩⟩,.VII,[([],nul),([true],odd),([false,false],even),([false,false,true],flat),([true,false,false],flat)]),
  (⟨⟨true,[],[true]⟩,⟨true,[false,false,false,false],[]⟩⟩,.V,[([],nul),([true],one),([false,false],two),([false,false,true],both),([false,false,false,false],nul),([true,false,false,false,false],one),([true,true],nul),([false,false,false,false,true,true],nul),([true,true,false,false,false,false],nul)]),
  (⟨⟨true,[true],[]⟩,⟨true,[],[false,false,false,false]⟩⟩,.V,[([],nul),([true],one),([false,false],two),([false,false,true],both),([false,false,false,false],nul),([true,false,false,false,false],one),([true,true],nul),([false,false,false,false,true,true],nul),([true,true,false,false,false,false],nul)]),
  (⟨⟨true,[true],[]⟩,⟨true,[false,false],[false,false]⟩⟩,.VII,[([],nul),([true],odd),([false,false],even),([false,false,true],flat),([true,false,false],flat)]),
  (⟨⟨true,[true],[]⟩,⟨true,[false,false,false,false],[]⟩⟩,.V,[([],nul),([true],one),([false,false],two),([false,false,true],both),([false,false,false,false],nul),([true,false,false,false,false],one),([true,true],nul),([false,false,false,false,true,true],nul),([true,true,false,false,false,false],nul)]),
  (⟨⟨true,[],[true,true]⟩,⟨false,[false],[false]⟩⟩,.V,[([],nul),([false],one),([true],two),([false,true],both),([true,true],nul),([true,true,false],one),([false,false],nul),([false,false,true,true],nul),([true,true,false,false],nul)]),
  (⟨⟨true,[],[true,true]⟩,⟨true,[false],[false]⟩⟩,.V,[([],nul),([false],one),([false,true],two),([true],both),([true,true],nul),([true,true,false],one),([false,false],nul),([false,false,true,true],nul),([true,true,false,false],nul)]),
  (⟨⟨false,[true],[true]⟩,⟨true,[],[false,false]⟩⟩,.V,[([],nul),([true],one),([false],two),([false,true],both),([false,false],nul),([true,false,false],one),([true,true],nul),([false,false,true,true],nul),([true,true,false,false],nul)])]
private theorem b0_0_ok : Correct 9 (Batch.project b0_0) :=
  Batch.sound b0_0 9 orbit0 (by decide +kernel)

private def b0_25 : Batch := [
  (⟨⟨false,[true],[true]⟩,⟨true,[false],[false]⟩⟩,.VII,[([],nul),([true],odd),([false],even),([false,true],flat),([true,false],flat)]),
  (⟨⟨false,[true],[true]⟩,⟨true,[false,false],[]⟩⟩,.V,[([],nul),([true],one),([false],two),([false,true],both),([false,false],nul),([true,false,false],one),([true,true],nul),([false,false,true,true],nul),([true,true,false,false],nul)]),
  (⟨⟨true,[true],[true]⟩,⟨true,[],[false,false]⟩⟩,.V,[([],nul),([true],one),([false,true],two),([false],both),([false,false],nul),([true,false,false],one),([true,true],nul),([false,false,true,true],nul),([true,true,false,false],nul)]),
  (⟨⟨true,[true],[true]⟩,⟨false,[false],[false]⟩⟩,.VII,[([],nul),([false],odd),([true],even),([false,true],flat),([true,false],flat)]),
  (⟨⟨true,[true],[true]⟩,⟨true,[false,false],[]⟩⟩,.V,[([],nul),([true],one),([false,true],two),([false],both),([false,false],nul),([true,false,false],one),([true,true],nul),([false,false,true,true],nul),([true,true,false,false],nul)]),
  (⟨⟨true,[true,true],[]⟩,⟨false,[false],[false]⟩⟩,.V,[([],nul),([false],one),([true],two),([false,true],both),([true,true],nul),([true,true,false],one),([false,false],nul),([false,false,true,true],nul),([true,true,false,false],nul)]),
  (⟨⟨true,[true,true],[]⟩,⟨true,[false],[false]⟩⟩,.V,[([],nul),([false],one),([false,true],two),([true],both),([true,true],nul),([true,true,false],one),([false,false],nul),([false,false,true,true],nul),([true,true,false,false],nul)]),
  (⟨⟨false,[true],[]⟩,⟨true,[false,false],[]⟩⟩,.V,[([],nul),([true],one),([false,true,false,true],two),([false,true,false],both),([false,false],nul),([true,false,false],one),([true,true],nul)]),
  (⟨⟨false,[true],[]⟩,⟨true,[],[false,false]⟩⟩,.V,[([],nul),([true],one),([false,true,false,true],two),([false,true,false],both),([false,false],nul),([true,false,false],one),([false,false,true],one),([true,true],nul),([false,false,true,true],nul),([true,true,false,false],nul)]),
  (⟨⟨false,[],[true]⟩,⟨true,[false,false],[]⟩⟩,.V,[([],nul),([true],one),([false,true,false,true],two),([false,true,false],both),([false,false],nul),([false,false,true],one),([true,false,false],one),([true,true],nul),([false,false,true,true],nul),([true,true,false,false],nul)]),
  (⟨⟨false,[],[true]⟩,⟨true,[],[false,false]⟩⟩,.V,[([],nul),([true],one),([false,true,false,true],two),([false,true,false],both),([false,false],nul),([true,false,false],one),([true,true],nul)])]
private theorem b0_25_ok : Correct 9 (Batch.project b0_25) :=
  Batch.sound b0_25 9 orbit0 (by decide +kernel)

private def orbit1 : Orbit := ⟨3,[0,14,16,30,41,43,53,55,69,71,89,91,98,108,114,124]⟩
private def b1_0 : Batch := [
  (⟨⟨false,[],[false,true]⟩,⟨true,[false],[true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false],[true]⟩,⟨false,[],[false,true]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[],[true,false]⟩,⟨true,[true],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[false]⟩,⟨false,[],[true,false]⟩⟩,.II,[([],nul)])]
private theorem b1_0_ok : Correct 9 (Batch.project b1_0) :=
  Batch.sound b1_0 9 orbit1 (by decide +kernel)

private def orbit2 : Orbit := ⟨3,[0,2,13,15,16,18,29,31,97,99,108,110,113,115,124,126]⟩
private def b2_0 : Batch := [
  (⟨⟨false,[],[false,true]⟩,⟨true,[],[true,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[false,true]⟩,⟨false,[],[true,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[false,true],[]⟩,⟨true,[true,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨false,[true,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[],[true,false]⟩,⟨true,[false,true],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨false,[false,true],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true,false],[]⟩,⟨true,[],[false,true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨false,[],[false,true]⟩⟩,.II,[([],nul)])]
private theorem b2_0_ok : Correct 9 (Batch.project b2_0) :=
  Batch.sound b2_0 9 orbit2 (by decide +kernel)

private def orbit3 : Orbit := ⟨3,[0,2,71,73,87,89,112,114]⟩
private def b3_0 : Batch := [
  (⟨⟨false,[],[false,true]⟩,⟨true,[true],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false],[true]⟩,⟨false,[],[true,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[],[true,false]⟩,⟨true,[false],[true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[false]⟩,⟨false,[],[false,true]⟩⟩,.II,[([],nul)])]
private theorem b3_0_ok : Correct 9 (Batch.project b3_0) :=
  Batch.sound b3_0 9 orbit3 (by decide +kernel)

private def orbit4 : Orbit := ⟨3,[0,3,13,14,17,18,28,31,97,98,108,111,112,115,125,126]⟩
private def b4_0 : Batch := [
  (⟨⟨false,[],[false,true]⟩,⟨true,[true,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[false,true]⟩,⟨false,[true,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[false,true],[]⟩,⟨true,[],[true,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨false,[],[true,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[],[true,false]⟩,⟨true,[],[false,true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨false,[],[false,true]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true,false],[]⟩,⟨true,[false,true],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨false,[false,true],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[]⟩,⟨true,[false,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[]⟩,⟨true,[],[false,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true]⟩,⟨true,[false,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true]⟩,⟨true,[],[false,false]⟩⟩,.II,[([],nul)])]
private theorem b4_0_ok : Correct 9 (Batch.project b4_0) :=
  Batch.sound b4_0 9 orbit4 (by decide +kernel)

private def orbit5 : Orbit := ⟨2,[0,1]⟩
private def b5_0 : Batch := [
  (⟨⟨true,[],[false,true]⟩,⟨true,[],[false,true]⟩⟩,.III,[([],nul),([false],one),([false,true],nul)]),
  (⟨⟨true,[],[false,true]⟩,⟨true,[],[true,false]⟩⟩,.III,[([],nul),([false],one),([false,true],nul),([true,false],nul)]),
  (⟨⟨true,[],[false,true]⟩,⟨true,[true,false],[]⟩⟩,.III,[([],nul),([false],one),([false,true],nul),([false,true,true,false],nul),([true,false,false,true],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨true,[false,true],[]⟩⟩,.III,[([],nul),([false],one),([false,true],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨true,[],[true,false]⟩⟩,.III,[([],nul),([false],one),([false,true],nul),([false,true,true,false],nul),([true,false,false,true],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨true,[true,false],[]⟩⟩,.III,[([],nul),([false],one),([false,true],nul),([true,false],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨true,[],[false,true]⟩⟩,.III,[([],nul),([false],one),([true,false],nul),([false,true],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨true,[false,true],[]⟩⟩,.III,[([],nul),([false],one),([true,false],nul),([false,true,true,false],nul),([true,false,false,true],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨true,[],[true,false]⟩⟩,.III,[([],nul),([false],one),([true,false],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨true,[],[false,true]⟩⟩,.III,[([],nul),([false],one),([true,false],nul),([false,true,true,false],nul),([true,false,false,true],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨true,[false,true],[]⟩⟩,.III,[([],nul),([false],one),([true,false],nul),([false,true],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨true,[true,false],[]⟩⟩,.III,[([],nul),([false],one),([true,false],nul)]),
  (⟨⟨true,[],[false,true]⟩,⟨true,[],[false,false]⟩⟩,.III,[([],nul),([false],one),([false,true],nul),([false,false],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨true,[false,false],[]⟩⟩,.III,[([],nul),([false],one),([false,true],nul),([false,false],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨true,[],[false,false]⟩⟩,.III,[([],nul),([false],one),([true,false],nul),([false,false],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨true,[false,false],[]⟩⟩,.III,[([],nul),([false],one),([true,false],nul),([false,false],nul)]),
  (⟨⟨false,[false],[true,true]⟩,⟨true,[],[false]⟩⟩,.III,[([],nul),([true],one),([false],nul),([true,true],nul)]),
  (⟨⟨false,[false],[true,true]⟩,⟨true,[false],[]⟩⟩,.III,[([],nul),([true],one),([false],nul),([true,true],nul)]),
  (⟨⟨false,[],[true,false,true]⟩,⟨true,[],[false]⟩⟩,.III,[([],nul),([true],one),([false],nul),([true,false,true],nul),([true,false,true,false],nul),([false,true,false,true],nul)]),
  (⟨⟨false,[],[true,false,true]⟩,⟨true,[false],[]⟩⟩,.III,[([],nul),([true],one),([false],nul),([true,false,true],nul),([false,true,false,true],nul),([true,false,true,false],nul)]),
  (⟨⟨false,[true,false,true],[]⟩,⟨true,[],[false]⟩⟩,.III,[([],nul),([true],one),([false],nul),([true,false,true],nul),([false,true,false,true],nul),([true,false,true,false],nul)]),
  (⟨⟨false,[true,false,true],[]⟩,⟨true,[false],[]⟩⟩,.III,[([],nul),([true],one),([false],nul),([true,false,true],nul),([true,false,true,false],nul),([false,true,false,true],nul)]),
  (⟨⟨false,[true,true],[false]⟩,⟨true,[],[false]⟩⟩,.III,[([],nul),([true],one),([false],nul),([true,true],nul)]),
  (⟨⟨false,[true,true],[false]⟩,⟨true,[false],[]⟩⟩,.III,[([],nul),([true],one),([false],nul),([true,true],nul)]),
  (⟨⟨true,[],[true]⟩,⟨false,[false,false],[false,false]⟩⟩,.III,[([],nul),([false],one),([true],nul),([false,false],nul)])]
private theorem b5_0_ok : Correct 9 (Batch.project b5_0) :=
  Batch.sound b5_0 9 orbit5 (by decide +kernel)

private def b5_25 : Batch := [
  (⟨⟨true,[true],[]⟩,⟨false,[false,false],[false,false]⟩⟩,.III,[([],nul),([false],one),([true],nul),([false,false],nul)]),
  (⟨⟨true,[],[true,true]⟩,⟨true,[],[false,false]⟩⟩,.III,[([],nul),([false],one),([true,true],nul),([false,false],nul)]),
  (⟨⟨true,[],[true,true]⟩,⟨true,[false,false],[]⟩⟩,.III,[([],nul),([false],one),([true,true],nul),([false,false],nul)]),
  (⟨⟨true,[true,true],[]⟩,⟨true,[],[false,false]⟩⟩,.III,[([],nul),([false],one),([true,true],nul),([false,false],nul)]),
  (⟨⟨true,[true,true],[]⟩,⟨true,[false,false],[]⟩⟩,.III,[([],nul),([false],one),([true,true],nul),([false,false],nul)]),
  (⟨⟨true,[true],[]⟩,⟨false,[false,false],[]⟩⟩,.III,[([],nul),([false],one),([true],nul),([false,false],nul)]),
  (⟨⟨true,[true],[]⟩,⟨false,[],[false,false]⟩⟩,.III,[([],nul),([false],one),([true],nul),([false,false],nul)]),
  (⟨⟨true,[],[true]⟩,⟨false,[false,false],[]⟩⟩,.III,[([],nul),([false],one),([true],nul),([false,false],nul)]),
  (⟨⟨true,[],[true]⟩,⟨false,[],[false,false]⟩⟩,.III,[([],nul),([false],one),([true],nul),([false,false],nul)])]
private theorem b5_25_ok : Correct 9 (Batch.project b5_25) :=
  Batch.sound b5_25 9 orbit5 (by decide +kernel)

private def orbit6 : Orbit := ⟨3,[0,3,12,15,17,18,29,30,37,38,41,42,52,55,56,59,69,70,73,74,84,87,88,91,96,99,108,111,113,114,125,126]⟩
private def b6_0 : Batch := [
  (⟨⟨true,[],[false,true]⟩,⟨false,[false],[true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[false,true]⟩,⟨false,[true],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[false],[true]⟩,⟨true,[],[false,true]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[false],[true]⟩,⟨true,[false,true],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[false],[true]⟩,⟨true,[],[true,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[false],[true]⟩,⟨true,[true,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨false,[false],[true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨false,[true],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨false,[false],[true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨false,[true],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true],[false]⟩,⟨true,[],[false,true]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true],[false]⟩,⟨true,[false,true],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true],[false]⟩,⟨true,[],[true,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true],[false]⟩,⟨true,[true,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨false,[false],[true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨false,[true],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true]⟩,⟨true,[false],[false,false,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true]⟩,⟨true,[false,false,false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[]⟩,⟨true,[false],[false,false,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[]⟩,⟨true,[false,false,false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[]⟩,⟨true,[false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true]⟩,⟨true,[false],[false]⟩⟩,.II,[([],nul)])]
private theorem b6_0_ok : Correct 9 (Batch.project b6_0) :=
  Batch.sound b6_0 9 orbit6 (by decide +kernel)

private def orbit7 : Orbit := ⟨3,[0,13,18,31,97,108,115,126]⟩
private def b7_0 : Batch := [
  (⟨⟨true,[],[false,true]⟩,⟨true,[false],[true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[false,true]⟩,⟨true,[true],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false],[true]⟩,⟨true,[],[false,true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false],[true]⟩,⟨true,[false,true],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false],[true]⟩,⟨true,[],[true,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false],[true]⟩,⟨true,[true,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨true,[false],[true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false,true],[]⟩,⟨true,[true],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨true,[false],[true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true,false]⟩,⟨true,[true],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[false]⟩,⟨true,[],[false,true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[false]⟩,⟨true,[false,true],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[false]⟩,⟨true,[],[true,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[false]⟩,⟨true,[true,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨true,[false],[true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,false],[]⟩,⟨true,[true],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true]⟩,⟨false,[false],[false,false,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true]⟩,⟨false,[false,false,false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[]⟩,⟨false,[false],[false,false,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[]⟩,⟨false,[false,false,false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[]⟩,⟨false,[false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true]⟩,⟨false,[false],[false]⟩⟩,.II,[([],nul)])]
private theorem b7_0_ok : Correct 9 (Batch.project b7_0) :=
  Batch.sound b7_0 9 orbit7 (by decide +kernel)

private def orbit8 : Orbit := ⟨2,[0,7]⟩
private def b8_0 : Batch := [
  (⟨⟨true,[false],[true]⟩,⟨true,[false],[true]⟩⟩,.IV,[([],nul),([false],flat),([true],flat)]),
  (⟨⟨true,[false],[true]⟩,⟨true,[true],[false]⟩⟩,.IV,[([],nul),([false],flat),([true],flat)]),
  (⟨⟨true,[true],[false]⟩,⟨true,[false],[true]⟩⟩,.IV,[([],nul),([false],flat),([true],flat)]),
  (⟨⟨true,[true],[false]⟩,⟨true,[true],[false]⟩⟩,.IV,[([],nul),([false],flat),([true],flat)]),
  (⟨⟨true,[false],[true]⟩,⟨true,[false],[false]⟩⟩,.IV,[([],nul),([false],flat),([true],flat)]),
  (⟨⟨true,[true],[false]⟩,⟨true,[false],[false]⟩⟩,.IV,[([],nul),([false],flat),([true],flat)]),
  (⟨⟨true,[true],[true]⟩,⟨true,[false],[false]⟩⟩,.IV,[([],nul),([false],flat),([true],flat)])]
private theorem b8_0_ok : Correct 9 (Batch.project b8_0) :=
  Batch.sound b8_0 9 orbit8 (by decide +kernel)

private def orbit9 : Orbit := ⟨3,[0,14,16,30,37,39,85,87]⟩
private def b9_0 : Batch := [
  (⟨⟨true,[false],[true]⟩,⟨false,[false,true],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[false,true],[]⟩,⟨true,[false],[true]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[false]⟩,⟨false,[true,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true,false],[]⟩,⟨true,[true],[false]⟩⟩,.II,[([],nul)])]
private theorem b9_0_ok : Correct 9 (Batch.project b9_0) :=
  Batch.sound b9_0 9 orbit9 (by decide +kernel)

private def orbit10 : Orbit := ⟨3,[0,2,28,30,39,41,55,57,69,75,85,91,108,110,112,114]⟩
private def b10_0 : Batch := [
  (⟨⟨true,[false],[true]⟩,⟨false,[true,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[false,true],[]⟩,⟨true,[true],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[false]⟩,⟨false,[false,true],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true,false],[]⟩,⟨true,[false],[true]⟩⟩,.II,[([],nul)])]
private theorem b10_0_ok : Correct 9 (Batch.project b10_0) :=
  Batch.sound b10_0 9 orbit10 (by decide +kernel)

private def orbit11 : Orbit := ⟨4,[0,14,23,25,99,108,117,122,162,173,180,187,193,207,214,216,1792,1806,1815,1817,1891,1900,1909,1914,1954,1965,1972,1979,1985,1999,2006,2008,2817,2831,2838,2840,2914,2925,2932,2939,2979,2988,2997,3002,3008,3022,3031,3033,3073,3087,3094,3096,3170,3181,3188,3195,3235,3244,3253,3258,3264,3278,3287,3289,12545,12559,12566,12568,12642,12653,12660,12667,12707,12716,12725,12730,12736,12750,12759,12761,13824,13838,13847,13849,13923,13932,13941,13946,13986,13997,14004,14011,14017,14031,14038,14040,14849,14863,14870,14872,14946,14957,14964,14971,15011,15020,15029,15034,15040,15054,15063,15065,15616,15630,15639,15641,15715,15724,15733,15738,15778,15789,15796,15803,15809,15823,15830,15832,20736,20750,20759,20761,20835,20844,20853,20858,20898,20909,20916,20923,20929,20943,20950,20952,22017,22031,22038,22040,22114,22125,22132,22139,22179,22188,22197,22202,22208,22222,22231,22233,23040,23054,23063,23065,23139,23148,23157,23162,23202,23213,23220,23227,23233,23247,23254,23256,23809,23823,23830,23832,23906,23917,23924,23931,23971,23980,23989,23994,24000,24014,24023,24025,24577,24591,24598,24600,24674,24685,24692,24699,24739,24748,24757,24762,24768,24782,24791,24793,26369,26383,26390,26392,26466,26477,26484,26491,26531,26540,26549,26554,26560,26574,26583,26585,27392,27406,27415,27417,27491,27500,27509,27514,27554,27565,27572,27579,27585,27599,27606,27608,27648,27662,27671,27673,27747,27756,27765,27770,27810,27821,27828,27835,27841,27855,27862,27864]⟩
private def b11_0 : Batch := [
  (⟨⟨false,[],[false,true]⟩,⟨true,[],[false,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[],[false,true]⟩,⟨true,[false,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[false,true],[]⟩,⟨true,[],[false,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[false,true],[]⟩,⟨true,[false,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[],[true,false]⟩,⟨true,[],[false,false]⟩⟩,.II,[([],nul)])]
private theorem b11_0_ok : Correct 9 (Batch.project b11_0) :=
  Batch.sound b11_0 9 orbit11 (by decide +kernel)

private def b11_5 : Batch := [
  (⟨⟨false,[],[true,false]⟩,⟨true,[false,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true,false],[]⟩,⟨true,[],[false,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true,false],[]⟩,⟨true,[false,false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[false,true,true]⟩,⟨false,[],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[false,true,true]⟩,⟨false,[false],[]⟩⟩,.II,[([],nul)])]
private theorem b11_5_ok : Correct 9 (Batch.project b11_5) :=
  Batch.sound b11_5 9 orbit11 (by decide +kernel)

private def b11_10 : Batch := [
  (⟨⟨true,[false],[true,true]⟩,⟨false,[],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false],[true,true]⟩,⟨false,[false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false,true,true],[]⟩,⟨false,[],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false,true,true],[]⟩,⟨false,[false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[],[true,true,false]⟩,⟨false,[],[false]⟩⟩,.II,[([],nul)])]
private theorem b11_10_ok : Correct 9 (Batch.project b11_10) :=
  Batch.sound b11_10 9 orbit11 (by decide +kernel)

private def b11_15 : Batch := [
  (⟨⟨true,[],[true,true,false]⟩,⟨false,[false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,true],[false]⟩,⟨false,[],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,true],[false]⟩,⟨false,[false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,true,false],[]⟩,⟨false,[],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,true,false],[]⟩,⟨false,[false],[]⟩⟩,.II,[([],nul)])]
private theorem b11_15_ok : Correct 9 (Batch.project b11_15) :=
  Batch.sound b11_15 9 orbit11 (by decide +kernel)

private def orbit12 : Orbit := ⟨4,[0,50,94,116,134,172,216,234,1549,1599,1611,1633,1683,1721,1749,1767,2581,2599,2643,2681,2699,2721,2765,2815,3096,3114,3142,3180,3230,3252,3264,3314,4877,4927,4939,4961,5011,5049,5077,5095,5376,5426,5470,5492,5510,5548,5592,5610,6424,6442,6470,6508,6558,6580,6592,6642,7957,7975,8019,8057,8075,8097,8141,8191,8960,9010,9054,9076,9094,9132,9176,9194,9493,9511,9555,9593,9611,9633,9677,9727,10509,10559,10571,10593,10643,10681,10709,10727,12056,12074,12102,12140,12190,12212,12224,12274,12301,12351,12363,12385,12435,12473,12501,12519,13848,13866,13894,13932,13982,14004,14016,14066,14848,14898,14942,14964,14982,15020,15064,15082,15381,15399,15443,15481,15499,15521,15565,15615,17176,17194,17222,17260,17310,17332,17344,17394,17677,17727,17739,17761,17811,17849,17877,17895,18709,18727,18771,18809,18827,18849,18893,18943,20224,20274,20318,20340,20358,20396,20440,20458,20501,20519,20563,20601,20619,20641,20685,20735,22016,22066,22110,22132,22150,22188,22232,22250,23064,23082,23110,23148,23198,23220,23232,23282,23565,23615,23627,23649,23699,23737,23765,23783,24600,24618,24646,24684,24734,24756,24768,24818,26133,26151,26195,26233,26251,26273,26317,26367,27149,27199,27211,27233,27283,27321,27349,27367,27648,27698,27742,27764,27782,27820,27864,27882,29461,29479,29523,29561,29579,29601,29645,29695,29976,29994,30022,30060,30110,30132,30144,30194,30976,31026,31070,31092,31110,31148,31192,31210,32525,32575,32587,32609,32659,32697,32725,32743]⟩
private def b12_0 : Batch := [
  (⟨⟨false,[],[false,true]⟩,⟨true,[false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[false,true],[]⟩,⟨true,[false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[],[true,false]⟩,⟨true,[false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true,false],[]⟩,⟨true,[false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[false,true],[true]⟩,⟨false,[false],[]⟩⟩,.II,[([],nul)])]
private theorem b12_0_ok : Correct 9 (Batch.project b12_0) :=
  Batch.sound b12_0 9 orbit12 (by decide +kernel)

private def b12_5 : Batch := [
  (⟨⟨true,[true],[false,true]⟩,⟨false,[],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,false],[true]⟩,⟨false,[],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[true,false]⟩,⟨false,[false],[]⟩⟩,.II,[([],nul)])]
private theorem b12_5_ok : Correct 9 (Batch.project b12_5) :=
  Batch.sound b12_5 9 orbit12 (by decide +kernel)

private def orbit13 : Orbit := ⟨3,[0,1,24,25,46,47,58,59,66,67,86,87,108,109,116,117]⟩
private def b13_0 : Batch := [
  (⟨⟨false,[false],[true]⟩,⟨true,[],[false,false]⟩⟩,.III,[([],nul),([true],one),([false,false],nul),([true,true],nul)]),
  (⟨⟨false,[false],[true]⟩,⟨true,[false,false],[]⟩⟩,.III,[([],nul),([true],one),([false,false],nul),([true,true],nul)])]
private theorem b13_0_ok : Correct 9 (Batch.project b13_0) :=
  Batch.sound b13_0 9 orbit13 (by decide +kernel)

private def orbit14 : Orbit := ⟨3,[0,1,30,31,108,109,114,115]⟩
private def b14_0 : Batch := [
  (⟨⟨true,[false],[true]⟩,⟨true,[false,false],[]⟩⟩,.III,[([],nul),([false,false,true,false,false,false,true,false,true],one),([false,true,false,false,true,false,true,false,false,true,false,false],nul),([true,false,false,true,false,false],nul),([false,false,true,false,false,true,false,false,true,false,false,true],nul),([true,false,false,true,false,false,false,true,false,false,true,false],nul),([false,false,true,false,false,true],nul),([false,true,false,false,true,false],nul),([false,true,false,false,true,false,false,true,false,false,true,false],nul),([true,false,false,true,false,false,true,false,false,true,false,false],nul)]),
  (⟨⟨true,[true],[false]⟩,⟨true,[],[false,false]⟩⟩,.III,[([],nul),([false,false,true,false,false,false,true,false,true],one),([true,false,false,true,false,false],nul),([false,true,false,false,true,false,true,false,false,true,false,false],nul),([false,true,false,false,true,false],nul),([false,false,true,false,false,true],nul),([true,false,false,true,false,false,false,true,false,false,true,false],nul),([false,false,true,false,false,true,false,false,true,false,false,true],nul),([true,false,false,true,false,false,true,false,false,true,false,false],nul),([false,true,false,false,true,false,false,true,false,false,true,false],nul)])]
private theorem b14_0_ok : Correct 9 (Batch.project b14_0) :=
  Batch.sound b14_0 9 orbit14 (by decide +kernel)

private def orbit15 : Orbit := ⟨3,[0,1,20,21,34,35,58,59,78,79,86,87,108,109,120,121]⟩
private def b15_0 : Batch := [
  (⟨⟨false,[true],[false]⟩,⟨true,[],[false,false]⟩⟩,.III,[([],nul),([true],one),([false,false],nul),([true,true],nul)]),
  (⟨⟨false,[true],[false]⟩,⟨true,[false,false],[]⟩⟩,.III,[([],nul),([true],one),([false,false],nul),([true,true],nul)])]
private theorem b15_0_ok : Correct 9 (Batch.project b15_0) :=
  Batch.sound b15_0 9 orbit15 (by decide +kernel)

private def orbit16 : Orbit := ⟨4,[0,42,70,116,158,172,216,242,1557,1599,1611,1657,1683,1697,1741,1767,6400,6442,6470,6516,6558,6572,6616,6642,7957,7999,8011,8057,8083,8097,8141,8167,9493,9535,9547,9593,9619,9633,9677,9703,12032,12074,12102,12148,12190,12204,12248,12274,12309,12351,12363,12409,12435,12449,12493,12519,14848,14890,14918,14964,15006,15020,15064,15090,17152,17194,17222,17268,17310,17324,17368,17394,18709,18751,18763,18809,18835,18849,18893,18919,22016,22058,22086,22132,22174,22188,22232,22258,23573,23615,23627,23673,23699,23713,23757,23783,27157,27199,27211,27257,27283,27297,27341,27367,27648,27690,27718,27764,27806,27820,27864,27890,29461,29503,29515,29561,29587,29601,29645,29671,29952,29994,30022,30068,30110,30124,30168,30194]⟩
private def b16_0 : Batch := [
  (⟨⟨true,[false,true],[true]⟩,⟨false,[],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[false,true]⟩,⟨false,[false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true,false],[true]⟩,⟨false,[false],[]⟩⟩,.II,[([],nul)]),
  (⟨⟨true,[true],[true,false]⟩,⟨false,[],[false]⟩⟩,.II,[([],nul)])]
private theorem b16_0_ok : Correct 9 (Batch.project b16_0) :=
  Batch.sound b16_0 9 orbit16 (by decide +kernel)

private def orbit17 : Orbit := ⟨3,[0,1,6,7,10,11,12,13,48,49,54,55,58,59,60,61,80,81,86,87,90,91,92,93,96,97,102,103,106,107,108,109]⟩
private def b17_0 : Batch := [
  (⟨⟨true,[],[true,false,true]⟩,⟨false,[],[false]⟩⟩,.III,[([],nul),([true,false],one),([false,true,false,true],nul),([true,false,true,false],nul)]),
  (⟨⟨true,[],[true,false,true]⟩,⟨false,[false],[]⟩⟩,.III,[([],nul),([false,true],one),([true,false,true,false],nul),([false,true,false,true],nul)]),
  (⟨⟨true,[true,false,true],[]⟩,⟨false,[],[false]⟩⟩,.III,[([],nul),([false,true],one),([true,false,true,false],nul),([false,true,false,true],nul)]),
  (⟨⟨true,[true,false,true],[]⟩,⟨false,[false],[]⟩⟩,.III,[([],nul),([true,false],one),([false,true,false,true],nul),([true,false,true,false],nul)])]
private theorem b17_0_ok : Correct 9 (Batch.project b17_0) :=
  Batch.sound b17_0 9 orbit17 (by decide +kernel)

private def orbit18 : Orbit := ⟨3,[0,14,16,30,57,59,73,75]⟩
private def b18_0 : Batch := [
  (⟨⟨false,[],[true]⟩,⟨true,[false],[false,false,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[],[true]⟩,⟨true,[false,false,false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[],[true]⟩,⟨true,[false],[false]⟩⟩,.II,[([],nul)])]
private theorem b18_0_ok : Correct 9 (Batch.project b18_0) :=
  Batch.sound b18_0 9 orbit18 (by decide +kernel)

private def orbit19 : Orbit := ⟨3,[0,2,37,43,53,59,112,114]⟩
private def b19_0 : Batch := [
  (⟨⟨false,[true],[]⟩,⟨true,[false],[false,false,false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true],[]⟩,⟨true,[false,false,false],[false]⟩⟩,.II,[([],nul)]),
  (⟨⟨false,[true],[]⟩,⟨true,[false],[false]⟩⟩,.II,[([],nul)])]
private theorem b19_0_ok : Correct 9 (Batch.project b19_0) :=
  Batch.sound b19_0 9 orbit19 (by decide +kernel)

def finiteCases : Answers :=
  Batch.project b0_0 ++
  Batch.project b0_25 ++
  Batch.project b1_0 ++
  Batch.project b2_0 ++
  Batch.project b3_0 ++
  Batch.project b4_0 ++
  Batch.project b5_0 ++
  Batch.project b5_25 ++
  Batch.project b6_0 ++
  Batch.project b7_0 ++
  Batch.project b8_0 ++
  Batch.project b9_0 ++
  Batch.project b10_0 ++
  Batch.project b11_0 ++
  Batch.project b11_5 ++
  Batch.project b11_10 ++
  Batch.project b11_15 ++
  Batch.project b12_0 ++
  Batch.project b12_5 ++
  Batch.project b13_0 ++
  Batch.project b14_0 ++
  Batch.project b15_0 ++
  Batch.project b16_0 ++
  Batch.project b17_0 ++
  Batch.project b18_0 ++
  Batch.project b19_0

theorem finiteCases_correct : Correct 9 finiteCases :=
 (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append (Correct.append b0_0_ok b0_25_ok) b1_0_ok) b2_0_ok) b3_0_ok) b4_0_ok) b5_0_ok) b5_25_ok) b6_0_ok) b7_0_ok) b8_0_ok) b9_0_ok) b10_0_ok) b11_0_ok) b11_5_ok) b11_10_ok) b11_15_ok) b12_0_ok) b12_5_ok) b13_0_ok) b14_0_ok) b15_0_ok) b16_0_ok) b17_0_ok) b18_0_ok) b19_0_ok)

end ClockSpectra.Profile
