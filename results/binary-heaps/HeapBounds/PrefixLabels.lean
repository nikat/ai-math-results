import HeapBounds.PrefixSchedule

/-! The signs, branch multipliers, root prices and exact retained words
are verified with integers. The only label-dependent price information
entering the match below is the pair of unweighted endpoint values. -/
namespace HeapBounds.TermCheck.PrefixData
open Payload Guard Guard.Prefix Truncation Routing

def compare (r s : Slice) := decide (0 < r.den ∧ 0 < s.den ∧
  r.num * (s.den:ℤ) = s.num * (r.den:ℤ))

def nz (r : Slice) := decide (r.num ≠ 0 ∧ 0 < r.den)

def bools (w : Guard.Word) : Routing.Word :=
  w.map fun a => match a with | .L => false | .H => true

def paired : Ticket → Block → Bool
  | .root x, .root y => compare x.term y.term && nz y.term
  | .edge _ w a, .edge z s h l =>
    decide (bools w = z ∧ z ≠ []) && compare a s && nz s && nz h && nz l
  | _, _ => false

def exactList : List Ticket → List Block → Bool
  | [],[] => true
  | i::t,e::u => paired i e && exactList t u
  | _,_ => false

noncomputable section
open scoped Classical

def Unweighted (b : Book) : Ticket → Block → Prop
  | .edge i w _, .edge _ _ x y =>
    (b i).price w = x.real ∧ (b i).price w.dropLast = y.real
  | _,_ => True

def Calibration (b : Book) (t : List Line) (u : List Block) :=
  List.Forall₂ (Unweighted b) (tickets t) u

def trim (t : List Label) := t.filter (fun a => decide (a.amount ≠ 0))

theorem equal {r s : Slice} (h : compare r s = true) : r.real = s.real := by
  obtain ⟨a,b,e⟩ := of_decide_eq_true h
  have hp : (0:ℝ) < r.den := by exact_mod_cast a
  have hq : (0:ℝ) < s.den := by exact_mod_cast b
  exact (div_eq_div_iff hp.ne' hq.ne').mpr (by exact_mod_cast e)

theorem nonzero {r : Slice} (h : nz r = true) : r.real ≠ 0 := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  apply div_ne_zero
  · exact_mod_cast a
  · exact_mod_cast b.ne'

theorem roundtrip (w : Guard.Word) : Payload.letters (bools w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [Payload.letters,bools] at ih ⊢ <;> exact ih

theorem match_one {b : Book} {t : Ticket} {e : Block}
    (test : paired t e = true) (h : Unweighted b t e) :
    trim (asLabels b t) = e.labels := by
  cases t <;> cases e <;> simp only [paired,Bool.and_eq_true,decide_eq_true_eq] at test
  case root.edge => contradiction
  case edge.root => contradiction
  case root.root x y =>
    have z := nonzero test.2
    simp only [trim,asLabels,Block.labels,equal test.1,List.filter_cons,Label.amount,
      z,ne_eq,not_false_eq_true,decide_true,ite_true,List.filter_nil]
    rw [Endpoint.term,Slice.real_mul]
  case edge.edge i w q z s hi lo =>
    obtain ⟨⟨⟨⟨⟨hw,hn⟩,m⟩,a⟩,x⟩,y⟩ := test
    have he : w ≠ [] := by
      intro h
      apply hn
      rw [← hw,h]
      rfl
    have agree : Payload.letters z = w := by rw [← hw,roundtrip]
    obtain ⟨l,r⟩ := h
    simp [trim,asLabels,Block.labels,he,agree,equal m,l,r,Label.amount,
      nonzero a,nonzero x,nonzero y]

theorem checked {b : Book} {t : List Ticket} {u : List Block}
    (test : exactList t u = true) (h : List.Forall₂ (Unweighted b) t u) :
    trim (t.flatMap (asLabels b)) = u.flatMap Block.labels := by
  induction h with
  | nil => rfl
  | cons he _ ih =>
    simp only [exactList,Bool.and_eq_true] at test
    rw [List.flatMap_cons,List.flatMap_cons,trim,List.filter_append]
    exact congrArg₂ (· ++ ·) (match_one test.1 he) (ih test.2)

theorem label_equiv {k s : ℕ} {p : Switch k s} {a cap : ℝ} {grid : Fast.Tree}
    {t : List Line} {b : Book}
    (h : Expansion p a grid (roots t) (items t b))
    (perm : (Sparse.sparseRun k 13).Perm (Fast.report grid 13))
    (bound : limit (items t b) ≤ cap/10^28) :
    (labels (compile h perm bound)).Perm (trim ((tickets t).flatMap (asLabels b))) := by
  let u := program (items t b)
  have hp : (Finset.univ : Finset (Fin u.length)).toList.Perm (List.finRange u.length) := by
    rw [← List.toFinset_finRange]
    exact List.toFinset_toList (List.nodup_finRange _)
  have eq : (List.finRange u.length).map u.get = u := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  have e := (hp.map u.get).trans (List.Perm.of_eq eq)
  have z := (e.flatMap_right rowLabels).append_left ((roots t).map Label.root)
  rw [List.flatMap_map] at z
  exact (z.trans (all_labels b t).symm).filter _

end
end HeapBounds.TermCheck.PrefixData
#print axioms HeapBounds.TermCheck.PrefixData.checked
#print axioms HeapBounds.TermCheck.PrefixData.label_equiv
