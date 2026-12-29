import HeapBounds.PrefixPack

/-!
# Ordered expansion of the six price schedules

A price book has ten entries. It is indexed by the conditional child
law, not by the visit word. A panel charges one entry with a common
signed factor and an entire list of prefix coefficients.
-/
namespace HeapBounds.TermCheck.PrefixData
open Truncation Routing Sparse Fast Payload
open Guard Guard.Prefix
open scoped Classical

inductive Source
  | oriented | directed | low | nine | safe | left0 | left1 | right0 | right1 | pool

abbrev Book := Source → Fee

inductive Line
  | root (r : Endpoint)
  | panel (i : Source) (s : Slice) (b : Basis)

inductive Ticket
  | root (r : Endpoint)
  | edge (i : Source) (w : Guard.Word) (s : Slice)

def chosen (d : ℕ) (v : Entry) := decide (d ≤ v.2.natAbs * 10^11)

def Line.emit : Line → List Ticket
  | .root r => [.root r]
  | .panel i s b => (b.data.filter (chosen b.den)).map
      (fun e => .edge i (decode 11 e.1) (s.mul ⟨e.2,b.den⟩))

def tickets (t : List Line) := t.flatMap Line.emit

noncomputable section

def Line.roots : Line → List ℝ
  | .root r => [r.term.real]
  | .panel _ _ _ => []

def Line.items (b : Book) : Line → List Item
  | .root _ => []
  | .panel i s t => [⟨t,s.real,b i⟩]

def roots (t : List Line) := t.flatMap Line.roots
def items (t : List Line) (b : Book) := t.flatMap (Line.items b)

def asLabels (b : Book) : Ticket → List Label
  | .root r => [.root r.term.real]
  | .edge i w q =>
    if w = [] then [] else
      [.visit w q.real ((b i).price w), .visit w.dropLast (-q.real) ((b i).price w.dropLast)]

theorem kept_single (w : Guard.Word) (q : ℝ) :
    kept (atom w q) = if w ≠ [] ∧ 1/10^11 ≤ |q| then {w} else ∅ := by
  ext v
  have iff : v ∈ kept (atom w q) ↔ v = w ∧ w ≠ [] ∧ 1/10^11 ≤ |q| := by
    constructor
    · intro h
      obtain ⟨hs,u⟩ := Finset.mem_filter.mp h
      obtain ⟨_,_,nz,_⟩ := mem_support.mp hs
      rw [coefficient w v q nz] at u
      split at u
      · rename_i e; exact ⟨e,e ▸ nz,u⟩
      · norm_num at u
    · rintro ⟨rfl,h,t⟩
      rw [kept,Finset.mem_filter,coefficient v v q h,ite_eq_left rfl]
      exact ⟨mem_support.mpr ⟨(q,v),by simp [atom],h,List.prefix_refl _⟩,t⟩
  rw [iff]
  split <;> simp_all

theorem one_chosen {d : ℕ} (hd : 0 < d) (e : Entry) :
    1/10^11 ≤ |Basis.price d e| ↔ chosen d e = true := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have he : |Basis.price d e| = (e.2.natAbs:ℝ)/d := by simp [Basis.price,abs_div,abs_of_pos hp]
  simp only [he,chosen,decide_eq_true_eq]
  rw [le_div_iff₀ hp,div_mul_eq_mul_div,div_le_iff₀ (by norm_num),one_mul]
  exact_mod_cast Iff.rfl

theorem one_price (b : Book) (i : Source) (s : Slice) {d : ℕ}
    (hd : 0 < d) (e : Entry) :
    rowLabels ((b i).row s.real (decode 11 e.1) (Basis.price d e)) =
      if chosen d e then asLabels b (.edge i (decode 11 e.1) (s.mul ⟨e.2,d⟩))
      else [] := by
  let w := decode 11 e.1
  have eq : (Slice.mk e.2 d).real = Basis.price d e := rfl
  simp only [rowLabels,Fee.row,kept_single,one_chosen hd,asLabels,Slice.real_mul,eq]
  by_cases hw : decode 11 e.1 = []
  · simp [hw]
  by_cases he : chosen d e = true
  · simp [hw,he,edgeLabels,coefficient _ _ _ hw]
  · simp [he]

theorem line_labels (b : Book) (l : Line) :
    l.emit.flatMap (asLabels b) =
      l.roots.map Label.root ++ (program (l.items b)).flatMap rowLabels := by
  cases l with
  | root => rfl
  | panel i s d =>
    simp only [Line.emit,Line.roots,Line.items,program,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_nil,List.nil_append,Item.rows,Basis.rows,List.flatMap_map]
    obtain ⟨n,hn,t⟩ := d
    induction t with
    | nil => rfl
    | cons a t ih =>
      simp only [List.filter_cons,List.flatMap_cons,one_price b i s hn] at ih ⊢
      split <;> simp_all

theorem all_labels (b : Book) (t : List Line) :
    ((tickets t).flatMap (asLabels b)).Perm
      ((roots t).map Label.root ++ (program (items t b)).flatMap rowLabels) := by
  unfold tickets roots items program
  induction t with
  | nil => exact .refl _
  | cons l t ih =>
    simp only [List.flatMap_cons,List.flatMap_append,List.map_append,line_labels,
      List.append_assoc,program]
    exact ((ih.append_left _).trans (List.perm_append_comm_assoc _ _ _)).append_left _

end
end HeapBounds.TermCheck.PrefixData
