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
  ∀ L : Int, 41 ≤ L → ∀ x y : Axis, x.ok L → y.ok L →
   (legal L x y → F L x y = mex (F L (x.prev L) y) (F L x (y.prev L))
                                       (F L (x.prev L) (y.prev L))) ∧
   (¬legal L x y → F L x y = 4)

def Agree (F : Score) (L c : Int) (x y : Axis) : Prop :=
  F L x y = F (L+2) (x.lift c) (y.lift c)

def Expand (F : Score) (L : Int) : Prop :=
  ∀ (x y : Axis) (c : Int), x.ok L → y.ok L → 0 ≤ c → c+7 ≤ L →
    x.gap c 7 → y.gap c 7 → Agree F L c x y

-- The rank belongs to the larger record, independently of the cut.
def rank (L : Int) (x y : Axis) : Nat := (L + x.idx L + y.idx L + 20).toNat

def Contracts (F : Score) (L : Int) (x y : Axis) : Prop :=
  ∀ c : Int, 0 ≤ c → c+9 ≤ L → x.gap c 9 → y.gap c 9 →
    F L x y = F (L-2) (x.drop c) (y.drop c)

variable {L c : Int} {F : Score} {x y : Axis}

theorem above_low (hL : L ≥ 41) (hx : x.ok L) (hy : y.ok L)
    (h : 0 ≤ coord L y x) : -10 < x.idx L := by
  have a := Axis.bounds hL hx
  have b := Axis.bounds hL hy
  apply Classical.byContradiction
  intro H
  have h0 : x.idx L = -10 := by omega
  unfold coord at h
  rw [h0] at h
  omega

-- A legal record has all three predecessors inside the square, though
-- some may be illegal. Each one has strictly smaller rank.
theorem legal.predecessors {P : Axis → Axis → Prop} (h : legal L x y)
    (hl : 41 ≤ L) (hx : x.ok L) (hy : y.ok L)
    (smaller : ∀ u v : Axis, u.ok L → v.ok L → rank L u v < rank L x y → P u v) :
    P (x.prev L) y ∧ P x (y.prev L) ∧ P (x.prev L) (y.prev L) := by
  have hi := above_low hl hx hy h.2
  have hj := above_low hl hy hx h.1
  have px := can_prev hx hl hi
  have py := can_prev hy hl hj
  have i := (Axis.prev_coord L x).2
  have j := (Axis.prev_coord L y).2
  exact ⟨smaller _ _ px hy (by unfold rank; omega), smaller _ _ hx py (by unfold rank; omega),
    smaller _ _ px py (by unfold rank; omega)⟩

theorem rank_drop (hl : 41 ≤ L) (hx : x.ok L) (hy : y.ok L) (d : Int) :
    rank (L-2) (x.drop d) (y.drop d) < rank L x y := by
  have ax := (Axis.bounds hl hx).2.2.1
  have ay := (Axis.bounds hl hy).2.2.1
  have dx := Axis.idx_drop hx d
  have dy := Axis.idx_drop hy d
  unfold rank
  omega

/-- A single strong induction covers both the three predecessors and the
two possible first contractions. The latter only need the smaller rank
of the record, never equality of its value with the original one. -/
theorem contraction_of_base (laws : Law F) (base : Expand F 41)
    (hl : 43 ≤ L) (ho : L%2 = 1) (hx : x.ok L) (hy : y.ok L) : Contracts F L x y := by
  induction eq : rank L x y using Nat.strongRecOn generalizing L x y with
  | ind n ih =>
    subst n
    intro c hc he cx cy
    obtain ⟨xc,ax,undoX⟩ := Axis.drop_ok hx hc cx he
    obtain ⟨yc,ay,undoY⟩ := Axis.drop_ok hy hc cy he
    by_cases first : L = 43
    · subst L
      have h := base _ _ _ xc yc hc (by omega) ax ay
      change F 41 _ _ = F 43 _ _ at h
      rw [undoX,undoY] at h
      exact h.symm
    obtain ⟨d,hd,hf,dx,dy,rx,ry⟩ := reserve_window (by omega : 45 ≤ L) x y
    have small : 43 ≤ L-2 := by omega
    have large : 41 ≤ L := by omega
    obtain ⟨xd,gx,fx⟩ := Axis.drop_ok hx hd dx (by omega)
    obtain ⟨yd,gy,fy⟩ := Axis.drop_ok hy hd dy (by omega)
    -- Establish just the auxiliary comparison by the local rule.
    have long : F L x y = F (L-2) (x.drop d) (y.drop d) := by
      have e := legal_lift (by omega : L-2 ≥ 41) xd yd hd (by omega) gx gy
      rw [show L-2+2 = L by omega,fx,fy] at e
      have a := laws L large x y hx hy
      have b := laws (L-2) (by omega) _ _ xd yd
      by_cases h : legal L x y
      · obtain ⟨pi,pj,pij⟩ := h.predecessors (P := Contracts F L) large hx hy
          (fun _ _ hu hv lt => ih _ lt hl ho hu hv rfl)
        obtain ⟨ux,tx⟩ := Axis.prev_drop hd hf dx rx
        obtain ⟨uy,ty⟩ := Axis.prev_drop hd hf dy ry
        have bound : d+9 ≤ L := by omega
        rw [a.1 h, b.1 (e.mpr h), pi d hd bound ux dy,
          pj d hd bound dx uy, pij d hd bound ux uy, tx, ty]
      · rw [a.2 h, b.2 (mt e.mp h)]
    by_cases far : c+2 ≤ d ∨ d+2 ≤ c
    case neg => rwa [Axis.same_drop cx dx far, Axis.same_drop cy dy far]
    -- Compare the two smaller records without assuming equality at c.
    have after (k : Int) (u : (x.drop k).ok (L-2)) (v : (y.drop k).ok (L-2)) :=
      ih _ (rank_drop large hx hy k) small (by omega) u v rfl
    obtain ⟨ux,vx,tx⟩ := Axis.two_drops cx dx far
    obtain ⟨uy,vy,ty⟩ := Axis.two_drops cy dy far
    have a := after c xc yc (dn c d) (by unfold dn; omega) (by unfold dn; omega) ux uy
    have b := after d xd yd (dn d c) (by unfold dn; omega) (by unfold dn; omega) vx vy
    rw [long, a, b, tx, ty]

theorem insertion_of_base (laws : Law F) (base : Expand F 41)
    (hl : 41 ≤ L) (ho : L%2 = 1) : Expand F L := by
  intro x y c hx hy hc he gx gy
  obtain ⟨ax,ex⟩ := Axis.lift_gap gx
  obtain ⟨ay,ey⟩ := Axis.lift_gap gy
  have h := contraction_of_base laws base (by omega : 43 ≤ L+2) (by omega)
    (Axis.lift_ok hx hc gx) (Axis.lift_ok hy hc gy) c hc (by omega) ax ay
  rw [show L+2-2=L by omega,ex,ey] at h
  exact h.symm

end Grundy
