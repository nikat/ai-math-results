import Cuts
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 1600000

-- The value 4 represents an option outside the quadrant.
@[inline] def mex (a b c : Nat) : Nat :=
  if a != 0 && b != 0 && c != 0 then 0
  else if a != 1 && b != 1 && c != 1 then 1
  else if a != 2 && b != 2 && c != 2 then 2 else 3

abbrev Score := Int → Axis → Axis → Nat

def Law (F : Score) : Prop :=
  ∀ L : Int, 49 ≤ L → ∀ x y : Axis, x.ok L → y.ok L →
   (legal L x y → F L x y = mex (F L (x.prev L) y) (F L x (y.prev L))
                                       (F L (x.prev L) (y.prev L))) ∧
   (¬legal L x y → F L x y = 4)

def Agree (F : Score) (L c : Int) (x y : Axis) : Prop :=
  F L x y = F (L+2) (x.lift c) (y.lift c)

def Expand (F : Score) (L : Int) : Prop :=
  ∀ (x y : Axis) (c : Int), x.ok L → y.ok L → 0 ≤ c → c+7 ≤ L →
    x.gap c 7 → y.gap c 7 → Agree F L c x y

def rank (L : Int) (x y : Axis) : Nat := (x.idx L + y.idx L + 20).toNat

variable {L c : Int} {F : Score} {x y : Axis}

theorem above_low (hL : L ≥ 49) (hx : x.ok L) (hy : y.ok L)
    (h : 0 ≤ coord L y x) : -10 < x.idx L := by
  have a := Axis.bounds hL hx
  have b := Axis.bounds hL hy
  apply Classical.byContradiction
  intro H
  have h0 : x.idx L = -10 := by omega
  unfold coord at h
  rw [h0] at h
  omega

-- First prove all long insertions for a given rank, using only smaller ranks.
theorem long_step (laws : Law F) (hL : L ≥ 49) (N : Nat)
    (ih : ∀ x y c, Axis.ok L x → Axis.ok L y → 0 ≤ c → c+7 ≤ L →
      Axis.gap c 7 x → Axis.gap c 7 y → rank (L+2) (x.lift c) (y.lift c) < N →
      Agree F L c x y)
    (hx : x.ok L) (hy : y.ok L) (hc : 0 ≤ c) (he : c+8 ≤ L)
    (gx : x.gap c 8) (gy : y.gap c 8) (hr : rank (L+2) (x.lift c) (y.lift c) = N) :
    Agree F L c x y := by
  have a := Axis.still gx
  have b := Axis.still gy
  have xl := Axis.lift_ok hx hc a
  have yl := Axis.lift_ok hy hc b
  have hL' : L+2 ≥ 49 := by omega
  have he' : c+7 ≤ L := by omega
  have e := legal_lift hL hx hy hc he' a b
  have l := laws L hL x y hx hy
  have r := laws (L+2) hL' _ _ xl yl
  unfold Agree
  by_cases h : legal L x y
  · have hi := above_low hL hx hy h.2
    have hj := above_low hL hy hx h.1
    obtain ⟨px,gpx,ex⟩ := Axis.before hx hL hc he gx hi
    obtain ⟨py,gpy,ey⟩ := Axis.before hy hL hc he gy hj
    have bx := (Axis.bounds hL' (Axis.lift_ok px hc gpx)).2.2.1
    have by' := (Axis.bounds hL' (Axis.lift_ok py hc gpy)).2.2.1
    have xi := (Axis.prev_coord (L+2) (x.lift c)).2
    have yi := (Axis.prev_coord (L+2) (y.lift c)).2
    rw [← ex] at xi
    rw [← ey] at yi
    unfold rank at hr
    have h1 := ih _ _ _ px hy hc he' gpx b (by unfold rank; omega)
    have h2 := ih _ _ _ hx py hc he' a gpy (by unfold rank; omega)
    have h3 := ih _ _ _ px py hc he' gpx gpy (by unfold rank; omega)
    unfold Agree at h1 h2 h3
    rw [l.1 h, r.1 (e.mp h), h1, h2, h3, ex, ey]
  · rw [l.2 h, r.2 (mt e.mpr h)]

theorem smaller_square (base : Expand F (L-2)) (hL : L ≥ 51)
    (hx : x.ok L) (hy : y.ok L) (hc : 0 ≤ c) (he : c+7 ≤ L)
    (gx : x.gap c 7) (gy : y.gap c 7) :
    ∃ (u v : Axis) (d : Int), u.ok L ∧ v.ok L ∧ 0 ≤ d ∧ d+8 ≤ L ∧
      u.gap d 8 ∧ v.gap d 8 ∧ u.lift d = x.lift c ∧ v.lift d = y.lift c ∧
      F L x y = F L u v := by
  obtain ⟨d,hd,hed,dx,dy⟩ := free_window hL x y
  by_cases disj : d+10 ≤ c ∨ c+7 ≤ d
  · obtain ⟨px,ax,ex⟩ := Axis.drop_ok hx hd dx hed
    obtain ⟨py,ay,ey⟩ := Axis.drop_ok hy hd dy hed
    obtain ⟨bx,kx,fx⟩ := Axis.square dx gx disj
    obtain ⟨by',ky,fy⟩ := Axis.square dy gy disj
    have c1 : 0 ≤ cut1 c d := by unfold cut1; split <;> omega
    have ec1 : cut1 c d + 7 ≤ L-2 := by unfold cut1; split <;> omega
    have c2 : 0 ≤ cut2 c d := by unfold cut2; split <;> omega
    have ec2 : cut2 c d + 8 ≤ L := by unfold cut2; split <;> omega
    have lx := Axis.lift_ok px c1 bx
    have ly := Axis.lift_ok py c1 by'
    have h1 := base _ _ _ px py hd (by omega) ax ay
    have h2 := base _ _ _ px py c1 ec1 bx by'
    unfold Agree at h1 h2
    rw [show L-2+2 = L by omega] at lx ly h1 h2
    rw [ex,ey] at h1
    exact ⟨_,_,_,lx,ly,c2,ec2,kx,ky,fx,fy,h1.symm.trans h2⟩
  · have ax : x.gap d 8 := by unfold Axis.gap sep at dx ⊢; omega
    have ay : y.gap d 8 := by unfold Axis.gap sep at dy ⊢; omega
    exact ⟨x,y,d,hx,hy,hd,by omega,ax,ay,Axis.coincide dx gx disj,Axis.coincide dy gy disj,rfl⟩

theorem step (laws : Law F) (hL : L ≥ 51) (base : Expand F (L-2)) : Expand F L := by
  suffices aux : ∀ N : Nat, ∀ (x y : Axis) (c : Int), x.ok L → y.ok L → 0 ≤ c →
      c+7 ≤ L → x.gap c 7 → y.gap c 7 → rank (L+2) (x.lift c) (y.lift c) = N →
      Agree F L c x y from fun x y c hx hy hc he gx gy => aux _ x y c hx hy hc he gx gy rfl
  intro N
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro x y c hx hy hc he gx gy hr
    obtain ⟨u,v,d,hu,hv,hd,hed,du,dv,eu,ev,eq⟩ :=
      smaller_square base hL hx hy hc he gx gy
    have H := long_step laws (by omega : L ≥ 49) N
      (fun x' y' c' h1 h2 h3 h4 g1 g2 lt => ih _ lt _ _ _ h1 h2 h3 h4 g1 g2 rfl)
      hu hv hd hed du dv (by rw [eu,ev,hr])
    unfold Agree at H ⊢
    rw [eq,H,eu,ev]

theorem insertion_of_base (laws : Law F) (base : Expand F 49) (n : Nat) :
    Expand F (49 + 2*(n : Int)) := by
  induction n with
  | zero => simpa using base
  | succ n ih =>
    apply step laws (by omega)
    rwa [show 49 + 2*((n+1 : Nat) : Int) - 2 = 49 + 2*(n : Int) by omega]

end Grundy
