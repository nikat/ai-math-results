import MSSC.PackPoly

/-! Rebase a verified machine subroutine by a constant offset, leaving
the caller's registers below it. Negative indirect addresses still
name logical register zero. Two temporary cells suffice. -/
namespace MSSC.Edition2.Rebase
open RAM RAM.Flow

def widths (W b : Nat) := W+b+5
def matchesAt (b : Nat) (m u : Mem) := ∀ i, u (b+i) = m i
def protectedAt (b : Nat) (u t : Mem) := ∀ j, j+2 < b → t j = u j

variable {b W H i j : Nat} {m u v t : Mem}

theorem protectedAt.trans (h : protectedAt b u v) (k : protectedAt b v t) :
    protectedAt b u t := fun j hj => (k j hj).trans (h j hj)

theorem protectedAt.write (h : protectedAt b u v) (x : Int) (hi : b ≤ i+2) :
    protectedAt b u (Flow.write v i x) :=
  fun j hj => (write_other (by omega) v x).trans (h j hj)

theorem stay (b : Nat) (u : Mem) : protectedAt b u u := fun _ _ => rfl

theorem matchesAt.update (h : matchesAt b m u) (j : Nat) (x : Int) :
    matchesAt b (write m j x) (write u (b+j) x) := by
  intro i
  simp only [write,Nat.add_left_cancel_iff,h i]

theorem matchesAt.scratch (h : matchesAt b m u) (hj : j < b) (x : Int) :
    matchesAt b m (write u j x) :=
  fun i => (write_other (by omega) u x).trans (h i)

theorem room (a : Addr H W i) (b : Nat) : Addr (b+H) (widths W b) (b+i) := by
  have l : Data (b+2) b := Nat.add_le_add_right (Nat.log2_le_self _) _
  have c := binary_data .add l a.data
  change Data _ ((b:Int)+i) at c
  rw [← Int.natCast_add] at c
  exact ⟨by have := a.high; omega,c.mono (by unfold widths;omega)⟩

def pointer (b i : Nat) :=
  Cmd.seq (.op (.literal (b-2) b))
    (.seq (.op (.literal (b-1) 0)) (.branch (b+i) (b-1)
      (.op (.add (b-2) (b-2) (b+i))) .skip))

theorem pointer_eval (hb : 2 ≤ b) (a : Addr H W i) (c : Addr H W (m i).toNat)
    (h : matchesAt b m u) :
    ∃ v k, k ≤ 5 ∧ Eval (b+H) (widths W b) (pointer b i) u v k ∧
      protectedAt b u v ∧ matchesAt b m v ∧ (v (b-2)).toNat = b+(m i).toNat := by
  have dst : Addr (b+H) (widths W b) (b-2) :=
    reg_room (by unfold widths;omega) (by omega)
  have tmp : Addr (b+H) (widths W b) (b-1) :=
    reg_room (by unfold widths;omega) (by omega)
  let x := write u (b-2) b
  let y := write x (b-1) 0
  have use : Eval (b+H) (widths W b) (.op (.literal (b-2) b)) u x 1 :=
    .op (.literal dst ((room a b).down (Nat.le_add_right ..)).data)
  have ini : Eval (b+H) (widths W b) (.op (.literal (b-1) 0)) x y 1 :=
    .op (.literal tmp ((room a b).down (Nat.zero_le _)).data)
  have ok : matchesAt b m y :=
    (h.scratch (j:=b-2) (by omega) _).scratch (by omega) _
  have save : protectedAt b u y :=
    ((stay b u).write (i:=b-2) _ (by omega)).write _ (by omega)
  have ptr : y (b-2) = b := (write_other (by omega) x 0).trans (write_same ..)
  have eq := ok i
  by_cases pos : 0 < m i
  · have total : Bin.add.apply (y (b-2)) (y (b+i)) = ↑(b+(m i).toNat : Nat) := by
      rw [Bin.apply,ptr,eq,Int.natCast_add,Int.toNat_of_nonneg (by omega)]
    have val : Data (widths W b) (Bin.add.apply (y (b-2)) (y (b+i))) := by
      rw [total]
      exact (room c b).data
    refine ⟨_,1+(1+(1+1+1)),by decide,use.seq (ini.seq
      (.thenPos (room a b) (by omega) (.op (.binary .add dst dst (room a b) val)) tmp ?_)),
      save.write _ (by omega),ok.scratch (by omega) _,?_⟩
    · rw [write_other (by omega),show y (b-1) = 0 from write_same ..]
      omega
    · rw [write_same,total,Int.toNat_natCast]
  · exact ⟨y,1+(1+(1+0)),by decide,use.seq (ini.seq
      (.elseNonpos (room a b) (by omega) (.skip _))),save,ok,by omega⟩

end MSSC.Edition2.Rebase
