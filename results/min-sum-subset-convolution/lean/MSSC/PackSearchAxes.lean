import MSSC.PackSearchKey

/-! Decode a matched pair to the physical masks. Varying its right
index preserves the donor and query mask. Varying the left index
preserves the partner and the whole displacement. -/
namespace MSSC.Edition2.Dense.SearchKey
open Block Masks Join Kron Covering.Quota

variable {m d r : Nat} {p : Sheet m d r} {v : Pattern p}
    (w : SearchKey v) (cap : p.L.need+p.L.q ≤ m) (x : w.L) (y : w.R)

theorem first_cell : v.front (w.place cap x y) = w.head x y := by
  simp only [Pattern.front,place,leftFin_pairFin,Cell.get_index]

theorem local_cells : v.blocks (w.place cap x y) = w.blocks cap x y := by
  simp only [Pattern.blocks,place,leftFin_pairFin,rightFin_pairFin,Little.digits_code]

theorem local_cuts : v.localCuts (w.cut x) = w.cuts := by
  simp only [Pattern.localCuts,cut,rightFin_pairFin,Little.digits_code]

theorem active : v.active (w.place cap x y) w.a := by
  rw [Pattern.active,first_cell,local_cells]
  exact ⟨w.front.cell_weight w.outer.isLt rfl _ _,fun j => p.tileValid cap _ _ _ _ _⟩

theorem physical : v.physical (w.head x y) w.a.val = w.front.E (w.entry x).val :=
  w.front.cell_E w.outer.isLt rfl _ _

theorem union_eq :
    (w.head x y).I ^^^ (w.head x y).J = Suffix.flip v.z.n (w.front.O (w.entry x).val) := by
  change remainder v.z.n (w.front.O (w.entry x).val) (w.front.J (w.column y).val) ^^^
    w.front.J (w.column y).val = _
  rw [remainder,Suffix.flip,Nat.xor_assoc (w.front.O _),Nat.xor_comm (w.front.J _),
    Nat.xor_assoc,Nat.xor_assoc (2^v.z.n-1),Nat.xor_self,Nat.xor_zero]
  rfl

theorem second_eq :
    v.V (w.place cap x y) (w.cut x) = Combinations.unrank v.D v.Y w.partner.val := by
  simp only [Pattern.V,Pattern.U,Pattern.unionMask,place,cut,leftFin_pairFin,rightFin_pairFin]
  exact suffix_eq ..

theorem row_digits (z : w.R) :
    p.source (v.localCode w.a.val) (w.blocks cap x y) w.cuts =
      p.source (v.localCode w.a.val) (w.blocks cap x z) w.cuts ∧
    p.maskZ (w.blocks cap x y) = p.maskZ (w.blocks cap x z) := by
  constructor
  · exact funext fun i => (p.tileRow cap (w.addr i) (w.splits i)
      (w.inner i) (w.X x i) (w.Y y i) (w.Y z i) (w.cuts i)).1
  · apply congrArg (Little.binary (n:=v.b) (m+d))
    funext j
    have eq (q : w.R) := p.tileSplit cap (w.addr j) (w.splits j) (w.inner j) (w.X x j) (w.Y q j)
    have f := (p.tileRow cap (w.addr j) (w.splits j) (w.inner j) (w.X x j) (w.Y y j)
      (w.Y z j) (w.cuts j)).2
    simp only [blocks,eq y,eq z,f]

theorem column_digits (z : w.L) :
    p.partner (w.blocks cap x y) w.cuts = p.partner (w.blocks cap z y) w.cuts ∧
    Pattern.Motion.letters p (w.blocks cap x y) (v.localCode w.a.val) =
      Pattern.Motion.letters p (w.blocks cap z y) (v.localCode w.a.val) := by
  have h (i : Fin v.b) := p.tileCol cap (w.addr i) (w.splits i)
    (w.inner i) (w.X x i) (w.X z i) (w.Y y i) (w.cuts i)
  exact ⟨funext fun i => (h i).1,congrArg (Little.binary (n:=v.b) (m+d))
    (funext fun i => (h i).2)⟩

theorem row (z : w.R) :
    v.donor (w.place cap x y) w.a (w.cut x) = v.donor (w.place cap x z) w.a (w.cut x) ∧
    v.T (w.place cap x y) = v.T (w.place cap x z) := by
  obtain ⟨a,b⟩ := w.row_digits cap x y z
  simp only [Pattern.donor,Pattern.T,Pattern.third,first_cell,physical,local_cells,local_cuts,
    union_eq,a,b,Pattern.U]
  simp only [Pattern.unionMask,place,rightFin_pairFin,and_self]

theorem col (z : w.L) :
    v.B (w.place cap x y) (w.cut x) = v.B (w.place cap z y) (w.cut z) ∧
    v.maskMotion (w.place cap x y) w.a.val = v.maskMotion (w.place cap z y) w.a.val := by
  obtain ⟨a,b⟩ := w.column_digits cap x y z
  simp only [Pattern.B,Pattern.maskMotion,second_eq,first_cell,local_cells,local_cuts,a,b]
  exact ⟨rfl,rfl⟩

def rectangle : Rectangle v where
  left := w.left
  right := w.right
  a := w.a
  place := w.place cap
  cut x _ := w.cut x
  valid := w.active cap
  row := w.row cap
  col x z y := w.col cap x y z

end MSSC.Edition2.Dense.SearchKey
