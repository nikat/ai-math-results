import MSSC.TierPools

/-! Scan the candidate multipliers against one shifted sequence of
probe maps per stage. The denominator stays fixed while the retained
modulus and the scale factor accumulate. -/
namespace MSSC.Covering.Tier.Plan
open Mixed Join ExactFilter

variable {n : Nat} (s : Plan n) (F : Fin n → Bool)
  (opened : Label n → Bool) (maps : Nat → MapSpec n)
  (β k : Nat) (f g h : Table n)

theorem active_eq (other : Nat → MapSpec n) :
    s.active F opened maps = s.active F opened other := by
  simp only [active,probes,cells,List.filter_map,List.map_map,Function.comp_def,cell]

theorem moving_shift (E : ProbeCell.Encode n) (i j : Nat) :
    Readout.moving s.r E (s.probes F opened (fun t => maps (i+t))) j =
      Readout.moving s.r E (s.probes F opened maps) (i+j) := by
  simp only [Readout.moving,probes,cells,List.flatMap_map]
  rfl

/-- The next (t) pools starting at index (i). -/
def remaining (i t : Nat) :=
  (List.range t).map fun j =>
    Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) (i+j)

theorem remaining_zero (t : Nat) :
    s.remaining F opened maps β k f g h 0 t = s.movers F opened maps β k f g h t := by
  simp only [remaining,movers,Nat.zero_add]

theorem remaining_cons (i t : Nat) :
    s.remaining F opened maps β k f g h i (t+1) =
      Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i ::
        s.remaining F opened maps β k f g h (i+1) t := by
  rw [remaining,List.range_succ_eq_map,List.map_cons,Nat.add_zero,List.map_map,remaining]
  apply congrArg (List.cons _)
  apply List.map_congr_left
  intro j _
  rw [Function.comp_apply,show i+j.succ = i+1+j by omega]

theorem future_shift (i t : Nat) :
    Readout.future s.r (s.encoder β k f g h)
        (s.probes F opened (fun j => maps (i+j))) t =
      s.remaining F opened maps β k f g h (i+1) t := by
  rw [Readout.future,remaining]
  apply List.map_congr_left
  intro j _
  rw [s.moving_shift,show i+(j+1) = i+1+j by omega]

/-- The offset identifies the current map. The second argument counts
the stages left, including the current one. -/
def picks (D B A u : Nat) : Nat → Nat → Nat → Nat → List Nat
  | _, 0, _, _ => []
  | i, t+1, m, Q =>
    let shifted := fun j => maps (i+j)
    let cs := s.probes F opened shifted
    let G := s.capacity F * (s.active F opened shifted).length
    let trial := Readout.scored s.r (s.encoder β k f g h) cs t D G A (m*u) Q
    let q := ((scan trial (ExactFilter.limit (B*u))).getD (0,0)).1
    q :: picks D B A u (i+1) t (m*u) (Q*q)

theorem picks_factors (D B A u i t m Q : Nat) :
    s.picks F opened maps β k f g h D B A u i t m Q =
      factors D B A u
        (Joint.genuine (shiftedInputForm β f g k h s.r) (s.capacity F) (s.active F opened maps))
        m Q (s.remaining F opened maps β k f g h i t) := by
  induction t generalizing i m Q with
  | zero => rfl
  | succ t ih =>
    rw [picks,s.remaining_cons,factors]
    dsimp only
    rw [s.probes_pick,s.genuine_active,s.active_eq F opened _ maps,
      s.moving_shift,Nat.add_zero,s.future_shift,ih]

/-- Modulus one retains every event, so the opening row counts
recover all moving capacities used in the common denominator. -/
theorem moving_cap (E : ProbeCell.Encode n) (i : Nat) :
    Joint.movingCount (s.probes F opened maps) (Readout.row s.r E 1) i =
      (Readout.moving s.r E (s.probes F opened maps) i).cap := by
  rw [←Readout.count_moving s.r E _ i (s.probes_admissible F opened maps i) 1 i
    (Nat.le_refl _),count,List.filter_eq_self.mpr (by intro e _; simp [keep,hit])]
  rfl

def scanDen (J : Nat) :=
  max 1 (s.capacity F * (s.active F opened maps).length) *
    ((List.range J).map fun i => max 1 (Joint.movingCount (s.probes F opened maps)
      (Readout.row s.r (s.encoder β k f g h) 1) i)).prod

theorem scanDen_eq (J : Nat) :
    s.scanDen F opened maps β k f g h J =
      Joint.common (Joint.genuine (shiftedInputForm β f g k h s.r) (s.capacity F)
        (s.active F opened maps) :: s.movers F opened maps β k f g h J) := by
  simp only [scanDen,s.moving_cap,Joint.common,List.map_cons,List.prod_cons,Joint.den,
    Joint.genuine,movers,List.map_map,Function.comp_def]

def scanFactors (J : Nat) :=
  s.picks F opened maps β k f g h (s.scanDen F opened maps β k f g h J)
    (n+β+7) (J+1) (2^bitWidth J (s.capacity F)) 0 J 1 1

theorem scanFactors_eq (J : Nat) :
    s.scanFactors F opened maps β k f g h J =
      ExactFilter.selected (shiftedInputForm β f g k h s.r) (n+β+7) (s.capacity F) J
        (s.movers F opened maps β k f g h J) (s.active F opened maps) := by
  rw [scanFactors,s.picks_factors,s.remaining_zero,s.scanDen_eq]
  rfl

end MSSC.Covering.Tier.Plan
