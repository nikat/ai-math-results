import HeapBounds.ReduceShortProof

/-!
# A single common family of terminal words

In the adaptive table one second high observation was pruned, although
a longer word with the same initial low run was retained. Supply the
second high price as an auxiliary row of weight zero. Cross products
against the three original rows check both auxiliary prices. No change
is made to either charge list or to any weighted total.
-/
namespace HeapBounds.Truncation.Concrete.Count.Reduce.Short
open TermCheck.Payload Routing Boundary Execute
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 9000000
set_option Elab.async false

private def first : Call :=
  ⟨[false, false, false, false, false, false, true], 902256300749625738289304, ⟨7264969137297019214302564583, 178674187342572235606635000⟩, ⟨5979274514367123582907619747, 143525166881738353192215000⟩⟩
private def rest : Call :=
  ⟨[false, false, false, false, false, false, false], 58474757097425103520498455, ⟨10520349586688962193410528235503, 275783608163260245658841122500⟩, ⟨8427826460184483982434300863, 215287750322607529788322500⟩⟩
private def exceptionRow : Call :=
  ⟨[false, false, false, false, false, false, true, false], 25448073353391912057117, ⟨199591512210090084562297393123, 4521042756774758125554772500⟩, ⟨9719577169030411966600785863, 215287750322607529788322500⟩⟩

def extraHigh : Call :=
  ⟨form 6 2, 0, ⟨6696962020059579558764309747, 143525166881738353192215000⟩, ⟨6840441653597742239018609747, 143525166881738353192215000⟩⟩

def regularRows := adaptiveRows.filter fun e => simple e.word
def normalizedRows := extraHigh :: regularRows
def normalized := normalizedRows.all Execute.change

theorem regular_counts : regularRows.length = 20 ∧ normalizedRows.length = 21 ∧
    normalizedRows.all (fun e => simple e.word && hasLow e) = true ∧
    ordinaryRows.all (fun e => simple e.word && hasLow e) = true := by
  decide +kernel

theorem restore (h : One) (g : Two) (ok : normalized = true) : adaptive = true := by
  have done := List.all_eq_true.mp ok
  have first_in : first ∈ regularRows :=
    (found (t := regularRows) (w := form 6 1) (e := first) rfl).1
  have rest_in : rest ∈ regularRows :=
    (found (t := regularRows) (w := form 7 0) (e := rest) rfl).1
  have ex : Execute.change exceptionRow = true := by
    refine adaptive_step h g first extraHigh rest exceptionRow (List.replicate 6 false) [] 1
      (Or.inl rfl) rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) ?_ ?_ ?_
    · exact done _ (List.mem_cons_of_mem _ first_in)
    · exact done _ (List.mem_cons_self)
    · exact done _ (List.mem_cons_of_mem _ rest_in)
  apply List.all_eq_true.mpr
  intro e he
  cases hs : simple e.word with
  | true => exact done _ (List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨he,hs⟩))
  | false =>
    have one : adaptiveRows.filter (fun z => !simple z.word) = [exceptionRow] := by rfl
    have hm : e ∈ adaptiveRows.filter (fun z => !simple z.word) :=
      List.mem_filter.mpr ⟨he,by simp [hs]⟩
    rw [one,List.mem_singleton] at hm
    exact hm.symm ▸ ex

theorem from_normalized (h : One) (hh : adaptiveHigh.all Execute.change = true)
    (base : ordinary = true) (alt : normalized = true)
    (m : mergesCheck = true) (v : visitsCheck = true) : EndpointPrices := by
  apply endpoint_prices h (twice h) hh
  rw [remaining,base,restore h (twice h) alt,m,v]
  rfl

end
end HeapBounds.Truncation.Concrete.Count.Reduce.Short

#print axioms HeapBounds.Truncation.Concrete.Count.Reduce.Short.from_normalized
