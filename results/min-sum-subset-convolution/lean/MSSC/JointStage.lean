import MSSC.Redact
import MSSC.Greedy

/-!
Select one coordinate using the genuine pool and all moving pools still
in scope. Only current-map reports are capped. In proofs the potential
omits equalities. Selection uses all visible events including equalities.
-/
namespace MSSC.Joint
open Select

def applyDigit (p : Nat) (c : Choice) (P : Pool) : Pool :=
  {P with events := P.events.filter (hit p c)}

def Moving (P : Pool) : Prop := ∀ e ∈ P.events, bad e = true

def allowed (A m p : Nat) (P : Pool) (c : Choice) : Bool :=
  decide (m * (applyDigit p c P).events.length ≤ A * P.cap)

def choose (D B A m p : Nat) (g P : Pool) (rest : List Pool) : Choice :=
  best (score p (flatten D (g :: P :: rest)))
    ((choices p B).filter (allowed A m p P))

/-- The fixed numerator A is one plus the initial number of moving
pools. The running multiplier m is two to the number of bits used. -/
structure Invariant (D B A m : Nat) (ps : List Pool) : Prop where
  pos : 0 < D
  fits : Compatible D ps
  small : SmallPools B ps
  bound : m * mass D (redact ps) ≤ D * A

variable {D B A m p : Nat} {ps : List Pool} {g P : Pool} {rest : List Pool}

theorem initial {ps : List Pool} (h : ∀ R ∈ ps, R.events.length ≤ R.cap)
    (small : SmallPools B ps) :
    Invariant (common ps) B ps.length 1 ps := by
  have k := compatible_common h
  refine ⟨common_pos ps,k,small,?_⟩
  rw [Nat.one_mul,←redact_length ps]
  exact mass_le k.redact

theorem Invariant.bound_one (h : Invariant D B A m ps) {R : Pool} (hr : R ∈ redact ps) :
    m * R.events.length ≤ A * R.cap := by
  apply Nat.le_of_mul_le_mul_left _ h.pos
  have e := individual h.fits.redact hr
  calc
    _ = m*(D*R.events.length) := by ac_rfl
    _ ≤ m*(mass D (redact ps)*R.cap) := Nat.mul_le_mul_left _ e
    _ = m*mass D (redact ps)*R.cap := by ac_rfl
    _ ≤ D*A*R.cap := Nat.mul_le_mul_right _ h.bound
    _ = _ := Nat.mul_assoc ..

theorem Invariant.step (h : Invariant D B A m ps) (u : Nat) {c : Choice}
    (hc : (8*u) * score (8*u) (flatten D (redact ps)) c ≤ 6*mass D (redact ps)) :
    Invariant D B A (m*u) (screen (8*u) c ps) := by
  refine ⟨h.pos,h.fits.screen _ _,h.small.screen _ _,?_⟩
  rw [redact_screen,mass_screen,Nat.mul_assoc]
  apply Nat.le_trans _ h.bound
  apply Nat.mul_le_mul_left
  rw [Nat.mul_assoc] at hc
  omega

theorem Moving.applyDigit (h : Moving P) (p : Nat) (c : Choice) :
    Moving (Joint.applyDigit p c P) := by
  intro e he
  exact h _ (List.mem_filter.mp he).1

theorem Moving.mem_redact (h : Moving P) (hp : P ∈ ps) : P ∈ redact ps := by
  apply List.mem_map.mpr
  exact ⟨P,hp,by rw [List.filter_eq_self.mpr h]⟩

theorem Invariant.accepts (h : Invariant D B A m (screen p c (g :: P :: rest)))
    (move : Moving P) : allowed A m p P c = true := by
  apply decide_eq_true
  have mem : applyDigit p c P ∈ screen p c (g :: P :: rest) :=
    List.mem_map.mpr ⟨P,by simp,rfl⟩
  exact h.bound_one ((move.applyDigit p c).mem_redact mem)

/-- Every trial meeting the averaging bound survives the report cap.
The visible minimizer therefore meets that bound too. -/
theorem choose_spec (h : Invariant D B A m (g :: P :: rest)) (move : Moving P)
    (hb : 0 < B) (u : Nat) (hu : 0 < u) :
    let p := 8*u
    let c := choose D B A (m*u) p g P rest
    c ∈ choices p B ∧ allowed A (m*u) p P c = true ∧
      Invariant D B A (m*u) (screen p c (g :: P :: rest)) := by
  let ps := g :: P :: rest
  let p := 8*u
  have hp : 0 < p := Nat.mul_pos (by decide) hu
  let xs := flatten D (redact ps)
  let visible := score p (flatten D ps)
  let done := fun c => allowed A (m*u) p P c = true
  have complete (c : Choice) (_ : c ∈ choices p B)
      (cap : p * score p xs c ≤ 6 * total xs) : done c :=
    (h.step u cap).accepts move
  have valid : ∀ e ∈ xs, Small B e := h.small.valid D
  obtain ⟨hm,cap⟩ := pick_spec p B hp hb xs valid
  let trials := (choices p B).filter (allowed A (m*u) p P)
  have mem : pick p B xs ∈ trials := List.mem_filter.mpr ⟨hm,complete _ hm cap⟩
  obtain ⟨win,least⟩ := best_spec visible trials (List.ne_nil_of_mem mem)
  obtain ⟨inList,doneWin⟩ := List.mem_filter.mp win
  obtain ⟨k,off⟩ := score_offset D p B ps hp
  refine ⟨inList,doneWin,h.step u ?_⟩
  exact bounded_minimizer p B hp hb xs valid visible k done _ complete
    (fun c hc _ => off c hc) inList doneWin
    (fun c hc hd => least c (List.mem_filter.mpr ⟨hc,hd⟩))

end MSSC.Joint
