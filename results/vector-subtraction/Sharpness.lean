import Transfer
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {L X Y i j u v b p r z : Int}

theorem witness_step (hb : Expand game 49) (hl : 49 ≤ L) (ho : L%2=1)
    (w : Witness L) : Witness (L+2) := by
  have move {X Y i j u v X' Y' : Int} {n : Nat} (val : atIndex L X Y i j = n)
      (ri : Rel L 3 0 i u) (rj : Rel L 3 0 j v)
      (hx : Off L X) (hy : Off L Y) (ax : sep 3 7 (L-X/2)) (ay : sep 3 7 (L-Y/2))
      (bi : Box L i) (bj : Box L j) (ex : offPlus L 3 X = X') (ey : offPlus L 3 Y = Y') :
      atIndex (L+2) X' Y' u v = n := by
    have h := transport hb hl ho (by decide : (2:Int) ≤ 3) (by omega) hx hy ax ay ri rj bi bj
    rw [ex,ey] at h
    exact h.symm.trans val
  obtain ⟨a,b,c,d⟩ := w
  refine ⟨move a (.inr ⟨1,1,?_⟩) (.inr ⟨1,0,?_⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          move b (.inr ⟨3,1,?_⟩) (.inr ⟨1,2,?_⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          move c (.inr ⟨2,0,?_⟩) (.inr ⟨0,1,?_⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
          move d (.inr ⟨4,2,?_⟩) (.inr ⟨2,3,?_⟩) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
    simp [Off,Box,lim,sep,offPlus,up] <;> (try split) <;> omega

theorem all_witnesses (hb : Expand game 49) (hw : SmallSharp)
    (L : Int) (hl : 3 ≤ L) (ho : L%2=1) : Witness L := by
  generalize eq : L.toNat = n
  induction n using Nat.strongRecOn generalizing L with
  | ind n ih =>
    by_cases small : L ≤ 49
    · exact hw L hl small ho
    have w := ih (L-2).toNat (by omega) (L-2) (by omega) (by omega) rfl
    have r := witness_step hb (by omega : 49 ≤ L-2) (by omega) w
    rwa [show L-2+2=L by omega] at r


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
