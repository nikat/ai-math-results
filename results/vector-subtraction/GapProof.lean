import GapSound
namespace Grundy.Pack
set_option autoImplicit false
set_option maxHeartbeats 1700000

def below (c : Int) (x : Axis) := decide (x.a ≤ c)
def afterCut (c : Int) (x : Axis) := decide (c < x.t)

theorem axis_gap_spec {x : Axis} {c : Int} (hx : x.ok 41) (hc : 0 ≤ c)
    (he : c+7 ≤ 41) (g : x.gap c 7) :
    let a := below c x
    let u := afterCut c x
    let X := (x.off 41).toNat
    let I := (x.idx 41+10).toNat
    (minX c.toNat a ≤ X ∧ X < maxX c.toNat a) ∧
    splitAt (mark I) c.toNat u = true ∧
    ((x.lift c).off 43).toNat = X+offset a ∧
    ((x.lift c).idx 43+10).toNat = grow I+jump u := by
  unfold Axis.ok at hx
  unfold Axis.gap sep at g
  by_cases h : x.t < 0
  · have z := hx.2.2.2.2.2.2.2.2.2.1 h
    simp only [below,afterCut,minX,maxX,splitAt,mark,offset,grow,jump,Axis.idx,
      Axis.off,Axis.lift,up,decide_eq_true_eq,z]
    (repeat' split) <;> (try simp only [decide_eq_true_eq]) <;> omega
  · have a : ((x.idx 41+10).toNat-10)/41=x.k.toNat := by unfold Axis.idx; omega
    have b : ((x.idx 41+10).toNat-10)%41=x.t.toNat := by unfold Axis.idx; omega
    simp only [below,afterCut,minX,maxX,splitAt,mark,offset,grow,jump,
      a,b,Axis.off,Axis.lift,up,decide_eq_true_eq]
    simp only [Axis.idx]
    (repeat' split) <;> (try simp only [decide_eq_true_eq]) <;> omega

theorem read_game {x y : Axis} {t : Tree} {L : Int} (hl : 41 ≤ L) (ht : L ≤ 43)
    (r : HasLaw L t) (hx : x.ok L) (hy : y.ok L) :
    game L x y = sampleAt L.toNat t (x.off L).toNat (y.off L).toNat
        (x.idx L+10).toNat (y.idx L+10).toNat := by
  have ax := Axis.bounds hl hx
  have ay := Axis.bounds hl hy
  rw [read_spec (by omega : 3 ≤ L) ht r
      (show Off L (x.off L) by unfold Off; omega)
      (show Off L (y.off L) by unfold Off; omega)
      (show Box L (x.idx L) by unfold Box lim; omega)
      (show Box L (y.idx L) by unfold Box lim; omega)]
  unfold game atIndex coord
  congr 1 <;> omega

theorem insertion_base {p q : Tree} (a : HasLaw 41 p) (b : HasLaw 43 q)
    (e : batch (checkGap p q) 0 257 = true) : Expand game 41 := by
  intro x y c hx hy hc he gx gy
  have ax := Axis.bounds (by decide : (41:Int) ≥ 41) hx
  have ay := Axis.bounds (by decide : (41:Int) ≥ 41) hy
  obtain ⟨ax',u,ex,ei⟩ := axis_gap_spec hx hc he gx
  obtain ⟨ay',v,ey,ej⟩ := axis_gap_spec hy hc he gy
  have m := batch_spec e (x.idx 41+10).toNat (Nat.zero_le _) (by omega)
  have g := sample_gap m (by omega) (by omega) (by omega) (by omega) ax' ay' u v
  change game 41 x y = game 43 (x.lift c) (y.lift c)
  rw [read_game (by decide) (by decide) a hx hy,
      read_game (by decide) (by decide) b (Axis.lift_ok hx hc gx) (Axis.lift_ok hy hc gy),
      ex,ey,ei,ej]
  exact g
end Grundy.Pack
