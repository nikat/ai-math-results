import HeapBounds.ReflectGrid
import HeapBounds.ReflectSix

/-! Complete height-six identities, with arbitrary endpoint prices. -/
namespace HeapBounds.TermCheck.PrefixData.Reflect
open Truncation Routing.Fast Guard
noncomputable section

theorem formation6 (f g : Price) :
    priceChange 63 .formation (Concrete.Level.table 6) f g =
    835274386110830744461341724767204358165261938709866923 /
    2789157380067616801121370341318543538193986928771072000 +
    g6l.value f + g6r.value g := by
  simpa only [Nat.cast_ofNat] using
    checked (m:=63) (by decide) (by decide) depth6 (table6 13) formation_test f g

theorem visit6 (f g : Price) :
    priceChange 63 .firstVisit (Concrete.Level.table 6) f g =
    2077773013994595728827086739512339277480646136556701 /
    4392373826878136694679323372155186674321239257907200 +
    j6l.value f + j6r.value g := by
  simpa only [Nat.cast_ofNat] using
    checked (m:=63) (by decide) (by decide) depth6 (table6 13) visit_test f g

end
end HeapBounds.TermCheck.PrefixData.Reflect

#print axioms HeapBounds.TermCheck.PrefixData.Reflect.formation6
#print axioms HeapBounds.TermCheck.PrefixData.Reflect.visit6
