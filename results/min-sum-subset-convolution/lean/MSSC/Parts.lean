import MSSC.MixedOrders

/-! Three parts per chunk, in outer, ordinary and mixed order. -/
namespace MSSC.Covering

abbrev Triple := List Tint × List Tint × List Tint

def tripleShape (t : Triple) : Shape := [t.1,t.2.1,t.2.2]

def mergeParts (ts : List Triple) : Triple :=
  ((ts.map Prod.fst).flatten, (ts.map (fun t => t.2.1)).flatten,
   (ts.map (fun t => t.2.2)).flatten)

def FitsChunks : List Triple → Shape → Prop
  | [], [] => True
  | t::ts, q::qs => (tripleShape t).flatten.Perm q ∧ FitsChunks ts qs
  | _, _ => False

end MSSC.Covering
