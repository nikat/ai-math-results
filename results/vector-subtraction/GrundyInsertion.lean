import Base
import Transfer

/-! The insertion lemma for T(2, 4m+1). No base hypothesis in the conclusion.
L = 2m+1 is odd. sep c 7 z means z is not strictly inside (c,c+7).
The artificial value 4 is used exactly for points outside the quadrant. -/
namespace Grundy
set_option autoImplicit false

/-- Every free interval of length nine on the larger board can be
shortened by two, including at illegal points. -/
theorem contraction {L c : Int} {x y : Axis}
    (hl : 43 ≤ L) (ho : L%2 = 1) (hx : x.ok L) (hy : y.ok L)
    (hc : 0 ≤ c) (he : c+9 ≤ L) (gx : x.gap c 9) (gy : y.gap c 9) :
    game L x y = game (L-2) (x.drop c) (y.drop c) :=
  contraction_of_base game_law Cert.checked hl ho hx hy c hc he gx gy

theorem insertion {L X Y i j c : Int}
    (hL : 41 ≤ L) (ho : L % 2 = 1)
    (hX : 0 ≤ X ∧ X < 2*L-1) (hY : 0 ≤ Y ∧ Y < 2*L-1)
    (hi : -10 ≤ i ∧ i ≤ 6*L) (hj : -10 ≤ j ∧ j ≤ 6*L)
    (hc : 0 ≤ c) (he : c+7 ≤ L)
    (a : sep c 7 (L-X/2)) (b : sep c 7 (L-Y/2))
    (u : sep c 7 (rho L i)) (v : sep c 7 (rho L j)) :
    atIndex L X Y i j =
    atIndex (L+2) (offPlus L c X) (offPlus L c Y) (idxPlus L c i) (idxPlus L c j) :=
  insertion_if Cert.checked hL ho hX hY hi hj hc he a b u v

/-- The insertion fails at length 6, even for a legal point in both games.
The cut is c = 1, the four marks are 1,1,7,7. -/
theorem gap_six_base :
    sep 1 6 (41-80/2) ∧ sep 1 6 (rho 41 7) ∧ sep 1 6 (rho 41 212) ∧
    offPlus 41 1 80 = 84 ∧ idxPlus 41 1 7 = 9 ∧ idxPlus 41 1 212 = 224 ∧
    atIndex 41 80 80 7 212 = 3 ∧ atIndex 43 84 84 9 224 = 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold sep; decide
  · unfold sep; decide
  · unfold sep; decide
  · decide
  · decide
  · decide
  · exact Pack.read_value (by decide) (by decide) Cert.from41
      (a:=80) (b:=80) (c:=17) (d:=222) (by decide +kernel)
      (by unfold Off; decide) (by unfold Off; decide) (by unfold Box; decide) (by unfold Box; decide) rfl rfl rfl rfl
  · exact Pack.read_value (by decide) (by decide) Cert.from43
      (a:=84) (b:=84) (c:=19) (d:=234) (by decide +kernel)
      (by unfold Off; decide) (by unfold Off; decide) (by unfold Box; decide) (by unfold Box; decide) rfl rfl rfl rfl

/-- Insertion at length six and contraction at length eight fail at
every odd size in the theorem. Insertion at cut nine propagates both
records without changing any of their marks. -/
theorem gap_six_all (L : Int) (hl : 41 ≤ L) (ho : L%2=1) :
    let x : Axis := ⟨1,0,0,7⟩
    let y : Axis := ⟨1,0,5,7⟩
    x.ok L ∧ y.ok L ∧ x.gap 1 6 ∧ y.gap 1 6 ∧
    (x.lift 1).ok (L+2) ∧ (y.lift 1).ok (L+2) ∧
    (x.lift 1).gap 1 8 ∧ (y.lift 1).gap 1 8 ∧
    (x.lift 1).drop 1 = x ∧ (y.lift 1).drop 1 = y ∧
    game L x y = 3 ∧ game (L+2) (x.lift 1) (y.lift 1) = 2 := by
  intro x y
  suffices valuesAt : game L x y = 3 ∧ game (L+2) (x.lift 1) (y.lift 1) = 2 by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,valuesAt⟩ <;>
      simp [x,y,Axis.ok,Axis.gap,sep,Axis.lift,Axis.drop,up,dn] <;> omega
  refine propagate (P := fun l => game l x y = 3 ∧ game (l+2) (x.lift 1) (y.lift 1) = 2)
    (by decide : (41:Int) ≤ 41) ?_ ?_ L hl ho
  · intro l h k _
    rw [show l=41 by omega]
    obtain ⟨_,_,_,_,_,_,a,b⟩ := gap_six_base
    exact ⟨a,b⟩
  · intro l h k old
    have move {n t : Int} (hn : 41 ≤ n) (odd : n%2=1) (ht : 0 ≤ t) (ht' : t ≤ 9) :
        game n ⟨1,0,0,t⟩ ⟨1,0,5,t⟩ = game (n+2) ⟨1,0,0,t⟩ ⟨1,0,5,t⟩ := by
      have inserted := expand_game_if Cert.checked n hn odd ⟨1,0,0,t⟩ ⟨1,0,5,t⟩ 9
        (by simp [Axis.ok]; omega) (by simp [Axis.ok]; omega) (by decide) (by omega)
        (by simp [Axis.gap,sep,ht']) (by simp [Axis.gap,sep,ht'])
      simpa only [Agree, Axis.lift, up, if_pos ht',if_pos (by decide : (1:Int) ≤ 9)] using inserted
    exact ⟨(move (t:=7) h k (by decide) (by decide)).symm.trans old.1,
      (move (n:=l+2) (t:=9) (by omega) (by omega) (by decide) (by decide)).symm.trans old.2⟩

-- The original counterexample is now an instance of the uniform theorem.
theorem gap_six :
    sep 1 6 (49-96/2) ∧ sep 1 6 (rho 49 7) ∧ sep 1 6 (rho 49 252) ∧
    offPlus 49 1 96 = 100 ∧ idxPlus 49 1 7 = 9 ∧ idxPlus 49 1 252 = 264 ∧
    atIndex 49 96 96 7 252 = 3 ∧ atIndex 51 100 100 9 264 = 2 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold sep; decide
  · unfold sep; decide
  · unfold sep; decide
  · decide
  · decide
  · decide
  · exact (gap_six_all 49 (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.1
  · exact (gap_six_all 49 (by decide) (by decide)).2.2.2.2.2.2.2.2.2.2.2

#print axioms contraction
#print axioms insertion
#print axioms gap_six
#print axioms gap_six_all
end Grundy
