import MSSC.PackIndexSum

/-! One true cell in its unique row batch. Original ordinary cuts
are indexed by subsets of the fixed suffix union. -/
namespace MSSC.Edition2.Dense
open Block Masks Kron Combinations Covering.Quota MSSC.Edition2.Suffix

variable {m d r : Nat} {p : Sheet m d r}

structure Target (w : Parcel p) where
  front : w.v.Front
  same : front.J = w.j
  row : Fin w.live
  here : w.global row.val = w.q.row front.code
  localCells : p.Tests w.v.b
  s : Nat
  cap : s < 2^w.v.D
  weight : ones w.v.D s = w.v.X + w.v.Y

namespace Target
variable {w : Parcel p} (z : Target w)

def γ := w.q.address (w.q.key z.front.code)
def T := w.v.third z.front.I w.j z.s z.localCells
def test := p.zWord (w.row z.row) (w.v.localCode z.γ) z.localCells
def record (data : Int × Int) : Record p.C w.v.b := (z.test,z.s,data)

theorem γ_lt : z.γ < 2^w.v.t := w.q.address_lt _

theorem transport (a : Nat) :
    w.donor z.row.val (z.γ ^^^ a) = w.v.physical z.front a := by
  have t := w.v.canonical z.front a
  dsimp only [Cell.free] at t
  rw [z.same] at t
  rw [Parcel.donor,z.here]
  exact t

abbrev Ordinary (w : Parcel p) := Fin (ways (w.v.X+w.v.Y) w.v.X)
abbrev Local (w : Parcel p) := Fin (p.cuts ^ w.v.b)
abbrev Address (w : Parcel p) := Fin (2^w.v.t)
abbrev Cut (w : Parcel p) := Ordinary w × Local w
abbrev Occ (w : Parcel p) := Address w × Cut w

def U (j : Ordinary w) := pick w.v.D z.s w.v.X j.val
def V (j : Ordinary w) := z.s ^^^ z.U j

theorem left (j : Ordinary w) : Fits w.v.D z.s w.v.X (z.U j) :=
  pick_fits (by rw [z.weight];exact j.isLt)

theorem split (j : Ordinary w) : Union w.v.D (z.U j) (z.V j) z.s ∧ Fits w.v.D z.s w.v.Y (z.V j) := by
  have t := (z.left j).split z.cap
  rwa [z.weight,Nat.add_sub_cancel_left] at t

theorem nums (j : Ordinary w) : number w.v.D z.s w.v.X (z.U j) = j.val :=
  number_pick (by rw [z.weight]; exact j.isLt)

theorem inverse {x y : Nat} (hx : x < 2^w.v.D) (hy : y < 2^w.v.D)
    (h : Union w.v.D x y z.s) (a : ones w.v.D x = w.v.X) :
    ∃ j : Ordinary w, z.U j = x ∧ z.V j = y := by
  have t := fits_of_union h hx a
  have lt := t.index
  rw [z.weight] at lt
  let j : Ordinary w := ⟨_,lt⟩
  have e : z.U j = x := t.restore
  refine ⟨j,e,?_⟩
  rw [V,e,← union_xor h hx hy z.cap,Nat.xor_comm x y,Nat.xor_assoc,Nat.xor_self,Nat.xor_zero]

def partX (b : Occ w) := p.source (w.v.localCode b.1.val) z.localCells (Little.digits b.2.2)
def partY (b : Occ w) := p.partner z.localCells (Little.digits b.2.2)
def outerE (b : Occ w) := w.v.physical z.front b.1.val
def A (b : Occ w) := w.v.first (z.outerE b) (z.U b.2.1) (z.partX b)
def B (b : Occ w) := w.v.second w.j (z.V b.2.1) (z.partY b)
def Valid (b : Occ w) :=
  ones w.v.z.n (z.outerE b) = w.v.z.i ∧ p.accepts (w.v.localCode b.1.val) z.localCells

instance (b : Occ w) : Decidable (z.Valid b) := by
  unfold Valid Sheet.accepts
  infer_instance

end Target
end MSSC.Edition2.Dense
