import Transfer
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {L X Y i j u v b p r z : Int}

theorem witness_step (hb : Expand game 41) (hl : 41 ≤ L) (ho : L%2=1)
    (w : Witness L) : Witness (L+2) := by
  have move {X Y i j u v X' Y' : Int} {n : Nat} (val : atIndex L X Y i j = n)
      (ri : Rel L 3 i u) (rj : Rel L 3 j v)
      (hx : Off L X) (hy : Off L Y) (ax : sep 3 7 (L-X/2)) (ay : sep 3 7 (L-Y/2))
      (bi : Box L i) (bj : Box L j) (ex : offPlus L 3 X = X') (ey : offPlus L 3 Y = Y') :
      atIndex (L+2) X' Y' u v = n := by
    have h := transport hb hl ho (by decide : (2:Int) ≤ 3) (by omega) hx hy ax ay ri rj bi bj
    rw [ex,ey] at h
    exact h.symm.trans val
  obtain ⟨a,b,c,d⟩ := w
  refine ⟨move a (.of_parts hl 1 1 ?_) (.of_parts hl 1 0 ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          move b (.of_parts hl 3 1 ?_) (.of_parts hl 1 2 ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          move c (.of_parts hl 2 0 ?_) (.of_parts hl 0 1 ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          move d (.of_parts hl 4 2 ?_) (.of_parts hl 2 3 ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [Off,Box,lim,sep,offPlus,up] <;> (try split) <;> omega

theorem all_witnesses (hb : Expand game 41) (hw : SmallSharp)
    (L : Int) (hl : 3 ≤ L) (ho : L%2=1) : Witness L :=
  propagate (by decide : (3:Int) ≤ 41) hw (witness_step hb) L hl ho

def Sharp (b p r z : Int) : Prop :=
  sg b z (z+1) = 1 ∧ sg b (z+p) (z+1+r) = 3 ∧
  sg b (p-1) r = 2 ∧ sg b (p-1+(p+r)) (r+(p+r)) = 3

theorem physical_witnesses (e : b = 2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (ez : z=(b+2)*L+b-1) (w : Witness L) : Sharp b p r z := by
  unfold Witness at w
  unfold atIndex at w
  rw [←e] at w
  rw [Int.add_mul] at ez
  rw [Int.mul_left_comm b 2] at er
  simp only [Int.mul_add,Int.mul_one,Int.mul_left_comm b 2 L,
    Int.mul_left_comm b 3 L,Int.mul_left_comm b 4 L] at w
  obtain ⟨a,d,f,g⟩ := w
  refine ⟨Eq.trans ?_ a, Eq.trans ?_ d, Eq.trans ?_ f, Eq.trans ?_ g⟩ <;>
    congr 1 <;> omega
end Grundy
