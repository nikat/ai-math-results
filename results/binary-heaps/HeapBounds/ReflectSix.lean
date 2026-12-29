import HeapBounds.ReflectForm

/-! The root and both child vectors are verified by integer reduction
on the height-six grid. The two phases have different input maps. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation.Routing.Fast
set_option maxRecDepth 50000
set_option maxHeartbeats 100000000
set_option Elab.async false

theorem depth6 : (report level6 13).all (fun e => decide (e.1.length ≤ 8)) = true := by
  decide +kernel

theorem formation_test : test 63 8 level6 .formation g6l g6r
    835274386110830744461341724767204358165261938709866923
    2789157380067616801121370341318543538193986928771072000 = true := by
  decide +kernel

theorem visit_test : test 63 8 level6 .firstVisit j6l j6r
    2077773013994595728827086739512339277480646136556701
    4392373826878136694679323372155186674321239257907200 = true := by
  decide +kernel

end HeapBounds.TermCheck.PrefixData.Reflect
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.formation_test
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.visit_test
