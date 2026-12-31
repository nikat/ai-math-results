import MSSC.GridAxis
import MSSC.GridExpand

/-! Separated offsets that point into the two prepared axes determine
an exact grid and a valid histogram stream, even for repeated offsets. -/
namespace MSSC.RAM.Flow.GridK
open Covering Kron

variable {n β k q p d W y L : Nat} {f g t : Table n} {ρ : Roles} {m : Mem}
    {α δ : Type} (as : List α) (bs : List δ)
    (X : α → Nat × Nat) (Y : δ → Nat × Nat) (A : α → δ → HistK.Point p d)

def OnAxes (β k : Nat) (f g t : Table n) (ρ : Roles) : Prop :=
  ∀ i ∈ as, ∀ j ∈ bs, (A i j).2.2 = 1 ∧ ∃ e : Index n,
    ((X i).2+(Y j).2 = 132*2^n+e.val ∧ (A i j).2.1 = AxisK.X β k f g t ρ e) ∨
    ((X i).2+(Y j).2 = 133*2^n+e.val ∧ (A i j).2.1 = AxisK.Y β k f g t ρ e)

variable (prep : AxisK.Prepared β k q f g t ρ m) (hk : k ≤ β)
include prep hk

theorem exact_of_axes (bits : AxisK.digits n β q + 4 ≤ W) (sep : 135*2^n ≤ y)
    (size : Data W ↑(p^d : Nat))
    (row : ∀ i ∈ as, ∀ j ∈ bs, (index (A i j).1).val = (X i).1+(Y j).1)
    (axes : OnAxes as bs X Y A β k f g t ρ) :
    Exact as bs X Y A m W y := by
  refine ⟨row,?_,fun i hi j hj => (axes i hi j hj).1,?_,?_⟩
  · intro i hi j hj
    obtain ⟨e,⟨addr,key⟩|⟨addr,key⟩⟩ := (axes i hi j hj).2
    · rw [addr,key,prep.vals.left]
    · rw [addr,key,prep.vals.right]
  · intro i hi j hj
    have pos := Nat.two_pow_pos n
    obtain ⟨e,⟨addr,_⟩|⟨addr,_⟩⟩ := (axes i hi j hj).2 <;> have := e.isLt <;> omega
  · intro i hi j hj
    have cap : Addr (p^d+1) W (p^d) := ⟨Nat.le_refl _,size⟩
    refine ⟨(cap.down (Nat.le_of_lt (index (A i j).1).isLt)).data,?_⟩
    obtain ⟨e,⟨_,key⟩|⟨_,key⟩⟩ := (axes i hi j hj).2
    · rw [key]
      exact Nat.le_trans (width_of_pow (x_bound prep hk e)) (by omega)
    · rw [key]
      exact Nat.le_trans (width_of_pow (y_bound prep hk e)) (by omega)

theorem sound_of_axes (len : as.length*bs.length ≤ 2^L)
    (axes : OnAxes as bs X Y A β k f g t ρ) :
    HistK.Sound L (AxisK.digits n β q) (as.flatMap fun i => bs.map (A i)) := by
  apply point_sound prep hk
  · simpa only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat]
      using len
  · intro x hx
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    exact (axes i hi j hj).1
  · intro x hx
    obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp hx
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,left|right⟩ := (axes i hi j hj).2
    · exact ⟨e,.inl left.2⟩
    · exact ⟨e,.inr right.2⟩

end MSSC.RAM.Flow.GridK
