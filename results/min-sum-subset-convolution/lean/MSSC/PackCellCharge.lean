import MSSC.PackCellIndex

/-! Relate the order with the second mask first to the precise
multinomial factor used in the profile proof. -/
namespace MSSC.Edition2.Masks.Cell
open Mask RAM.Flow.Butterfly Binary Site Covering.Quota MSSC.Edition2.Suffix

variable {m i j : Nat} (x : Cell m i j)

theorem O_lt : x.O < 2^m := x.split.2.1
theorem O_count : ones m x.O = m-j-i := x.split.2.2.2

theorem J_of : Suffix.flip m (x.I ^^^ x.O) = x.J := by
  rw [union_xor x.split.1 x.wI x.O_lt x.free_lt,free,Suffix.flip,Suffix.flip,Nat.xor_assoc,
    Nat.xor_self,Nat.xor_zero]

theorem disjoint : Apart m x.I x.O := by
  intro k hk
  rw [x.split.1 k hk];have := binary x.free k;omega

theorem legal_pair {l : Nat} (size : m = i+j+l) :
    legal i l (unravel m x.I) (unravel m x.O) = true := by
  simp only [legal,weight_num x.wI,weight_num x.O_lt,x.aI,x.O_count,
    show m-j-i=l by omega,beq_self_eq_true,Bool.and_true,Site.disjoint,beq_iff_eq]
  apply checked
  intro a ha
  rw [offset_unravel x.wI,offset_unravel x.O_lt]
  have h := x.disjoint a ha
  rw [← bit_cell,← bit_cell] at h
  cases r : bit x.I a <;> cases s : bit x.O a <;> simp [distinct,r,s] at h ⊢

def inverse (m i j a o : Nat) : Nat :=
  let b := Suffix.flip m (a ^^^ o)
  Combinations.rank m j b * ways (m-j) i +
    Combinations.rank (m-j) i (gather m (Suffix.flip m b) a)

theorem inverse_index : inverse m i j x.I x.O = x.index.val := by
  dsimp only [inverse]
  rw [x.J_of]
  rfl

theorem count_bound (i j l : Nat) : count (i+j+l) i j ≤ mass i j l := by
  let m := i+j+l
  let f := fun a (_ : Nat) =>
    if h : a < count m i j then
      let x := get (m:=m) (i:=i) (j:=j) ⟨a,h⟩
      (x.I,x.O)
    else (0,0)
  have le : (↑(nsum (fun _ => 1) (count m i j)) : Int) ≤ pairs (n:=m) (legal i l) := by
    apply charge_pairs f (fun a o => (inverse m i j a o,0))
    intro a ha b hb
    let u : Fin (count m i j) := ⟨a,ha⟩
    simp only [f,dite_eq_left ha]
    exact ⟨(get u).wI,(get u).O_lt,(get u).legal_pair rfl,
      Prod.ext ((get u).inverse_index.trans (congrArg Fin.val (index_get u))) (by omega)⟩
  rw [Rows.sum_const,Nat.mul_one,legal_mass] at le
  exact Int.ofNat_le.mp le

theorem count_pos (i j l : Nat) : 0 < count (i+j+l) i j :=
  Nat.mul_pos ((ways_pos ..).mpr (by omega)) ((ways_pos ..).mpr (by omega))

end MSSC.Edition2.Masks.Cell
