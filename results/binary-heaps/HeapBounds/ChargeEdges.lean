import HeapBounds.ChargeProof

/-! # Paired endpoint charges

A kept prefix uses one signed multiplier for its two prices.
The sign at the shorter word is reversed before applying the
rounding test. The matching relation retains the word and the
unweighted cost at both endpoints. -/

namespace HeapBounds.TermCheck.Payload
open Truncation Guard.Prefix

inductive Block where
  | root (r : Endpoint)
  | edge (w : Routing.Word) (a hi lo : Slice)

def Block.terms : Block → List Slice
  | .root r => [r.term]
  | .edge _ a hi lo => [a.mul hi, (a.mul lo).neg]

noncomputable section
open scoped Classical

inductive Label where
  | root (value : ℝ)
  | visit (w : Guard.Word) (multiplier price : ℝ)

def Label.amount : Label → ℝ
  | .root a => a
  | .visit _ a b => a*b

def letters (w : Routing.Word) : Guard.Word :=
  w.map fun b => if b then Guard.Letter.H else Guard.Letter.L

def Block.labels : Block → List Label
  | .root r => [.root (r.factor.real * r.cost.real)]
  | .edge w a hi lo =>
    [.visit (letters w) a.real hi.real, .visit (letters w).dropLast (-a.real) lo.real]

theorem Block.priced (b : Block) :
    b.labels.map Label.amount = b.terms.map Slice.real := by
  cases b <;> simp [Block.labels,Block.terms,Label.amount,Endpoint.term,
    Slice.real_mul,Slice.real_neg,neg_mul]

def edgeLabels (r : Guard.Prefix.Row) (w : Guard.Word) : List Label :=
  let a := r.factor * coeff r.law w
  [.visit w a (r.pay w), .visit w.dropLast (-a) (r.pay w.dropLast)]

def rowLabels (r : Guard.Prefix.Row) := (kept r.law).toList.flatMap (edgeLabels r)

theorem row_priced (r : Guard.Prefix.Row) :
    (rowLabels r).map Label.amount = atoms r := by
  simp [rowLabels,atoms,List.map_flatMap,edgeLabels,Label.amount,neg_mul]
  rfl

variable {k s : ℕ} {p : Switch k s} {a cap : ℝ}

def labels (t : Plan p a cap) : List Label :=
  ((t.roots.map Label.root) ++ (Finset.univ : Finset (Fin t.size)).toList.flatMap
    (fun i => rowLabels (t.rows i))).filter (fun e => decide (e.amount ≠ 0))

theorem pricing (t : Plan p a cap) :
    (labels t).map Label.amount = t.entries := by
  have eq : (t.roots.map Label.root).map Label.amount = t.roots := by
    rw [List.map_map]
    exact List.map_id _
  have e : (((t.roots.map Label.root) ++
      (Finset.univ : Finset (Fin t.size)).toList.flatMap
      (fun i => rowLabels (t.rows i))).map Label.amount) =
      (t.roots ++ (Finset.univ : Finset (Fin t.size)).toList.flatMap
      (fun i => atoms (t.rows i))) := by
    simp only [List.map_append,eq,List.map_flatMap,row_priced]
  rw [Plan.entries,removeZeros,← e,List.filter_map]
  rfl

theorem upper {p₆ : Switch 6 s} {p₇ : Switch 7 s} {p₈ : Switch 8 s}
    {a₆ a₇ a₈ c₆ c₇ c₈ : ℝ}
    (t₆ : Plan p₆ a₆ c₆) (t₇ : Plan p₇ a₇ c₇) (t₈ : Plan p₈ a₈ c₈)
    {zs : List ℤ} {table : List Block}
    (checked : check zs (table.flatMap Block.terms) = true)
    (realized : (labels t₆ ++ labels t₇ ++ labels t₈).Perm (table.flatMap Block.labels)) :
    Matches zs (t₆.entries ++ t₇.entries ++ t₈.entries) := by
  apply matches_of checked
  have h := realized.map Label.amount
  simp only [List.map_append,pricing,List.map_flatMap,Block.priced] at h ⊢
  exact h

end
end HeapBounds.TermCheck.Payload

#print axioms HeapBounds.TermCheck.Payload.upper
