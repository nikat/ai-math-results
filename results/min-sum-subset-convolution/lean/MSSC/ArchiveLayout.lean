import MSSC.ArchivePosition

/-! The generator tapes are contiguous after the directory. A second
prefix sum assigns one whole packet and workspace to each split. -/
namespace MSSC.RAM.Flow.ArchiveK
open Covering Covering.Bundle ScoreK

variable {n : Nat} (ps : List (Part n)) (d J : Nat) (space : Part n → Nat)

noncomputable def gen : Part n → Nat :=
  position (fun p => (bases p J).length) (d+1+ps.length) ps

def top := d+1+ps.length+(ps.map fun p => (bases p J).length).sum

def blockWidth (p : Part n) :=
  2*p.keys.length+8+space p+offset J+3+21+12*p.plan.B.length+4*n+18*2^n

noncomputable def plan : MountK.Plan n :=
  let start := position (blockWidth J space) (top ps d J) ps
  let work := fun p => start p+2*p.keys.length+8
  { keys := fun p => p.keys
    pt := start
    work := work
    root := fun p => work p+space p+offset J+3 }

def bottom := top ps d J + (ps.map (blockWidth J space)).sum

local notation "P" => plan ps d J space

theorem gen_at (nd : ps.Nodup) (j : Nat) (hj : j < ps.length) :
    gen ps d J ps[j] = positionAt (fun p => (bases p J).length) (d+1+ps.length) ps j :=
  position_at _ _ _ nd j hj

theorem pt_at (nd : ps.Nodup) (j : Nat) (hj : j < ps.length) :
    (P).pt ps[j] = positionAt (blockWidth J space) (top ps d J) ps j :=
  position_at _ _ _ nd j hj

theorem gen_range (nd : ps.Nodup) {p : Part n} (hp : p ∈ ps) :
    d+1+ps.length ≤ gen ps d J p ∧ gen ps d J p+(bases p J).length ≤ top ps d J :=
  position_bounds (fun p => (bases p J).length) _ ps nd hp

theorem gen_order (nd : ps.Nodup) :
    ps.Pairwise fun p q => gen ps d J p+(bases p J).length ≤ gen ps d J q :=
  position_order (fun p => (bases p J).length) _ ps nd

theorem setup_eq (p : Part n) : (P).setup p J = (P).work p + space p := by
  unfold MountK.Plan.setup
  change (P).work p+space p+offset J+3-offset J-3 = _
  omega

theorem end_eq (p : Part n) :
    KeyK.within p.plan ((P).root p) = (P).pt p + blockWidth J space p := by
  rw [KeyK.within_eq,blockWidth]
  change (P).pt p+2*p.keys.length+8+space p+offset J+3+21+12*p.plan.B.length+4*n+18*2^n = _
  omega

theorem next_pt (nd : ps.Nodup) (j : Nat) (hj : j+1 < ps.length) :
    (P).pt ps[j+1] = KeyK.within ps[j].plan ((P).root ps[j]) := by
  have lt : j < ps.length := by omega
  rw [end_eq,pt_at ps d J space nd _ hj,pt_at ps d J space nd _ lt,position_step _ _ _ j lt]

theorem plan_range (nd : ps.Nodup) {p : Part n} (hp : p ∈ ps) :
    top ps d J ≤ (P).pt p ∧ KeyK.within p.plan ((P).root p) ≤ bottom ps d J space := by
  rw [end_eq]
  exact position_bounds (blockWidth J space) _ ps nd hp

theorem plan_order (nd : ps.Nodup) :
    ps.Pairwise fun p q => KeyK.within p.plan ((P).root p) ≤ (P).pt q := by
  simp only [end_eq]
  exact position_order (blockWidth J space) (top ps d J) ps nd

theorem place {b x : Nat} (nd : ps.Nodup) (npos : 3 ≤ n) (start : 135*2^n+6 ≤ d)
    (next : bottom ps d J space ≤ b) (last : b ≤ x-10) :
    Place (P) ps J d (top ps d J) (bottom ps d J space) b x := by
  refine ⟨npos,start,Nat.le_add_right ..,Nat.le_add_right ..,next,last,
    fun p hp => (plan_range ps d J space nd hp).1,fun _ _ => Nat.le_refl _,?_,?_,
    fun p hp => (plan_range ps d J space nd hp).2,plan_order ps d J space nd⟩
  · intro p _
    rw [setup_eq]
    exact Nat.le_add_right ..
  · intro p _
    change offset J+3 ≤ (P).work p+space p+offset J+3
    omega

theorem site {i B base : Nat} (nd : ps.Nodup) (start : 135*2^n+6 ≤ d)
    (room : ∀ p ∈ ps, PayK.reservedLimit n ((P).work p) (2^(p.maps i).bits) p.keys.length B ≤
      (P).work p+space p)
    (high : bottom ps d J space ≤ base) :
    ∀ p ∈ ps, (P).Site p i J B base := by
  intro p hp
  obtain ⟨lo,hi⟩ := plan_range ps d J space nd hp
  refine ⟨.refl _,?_,Nat.le_refl _,?_,?_⟩
  · have := Nat.two_pow_pos n
    unfold top at lo
    omega
  · rw [setup_eq]
    exact room p hp
  · rw [KeyK.within_eq] at hi
    omega

end MSSC.RAM.Flow.ArchiveK
