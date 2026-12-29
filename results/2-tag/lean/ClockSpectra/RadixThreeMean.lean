import ClockSpectra.RadixThreeCore

/-!
Two opposite first digits suffice to compute the total displacement for
the translation and piecewise-translation cases. The two evaluations
remain opposite after each step.
-/
namespace ClockSpectra.RadixThree
open Profile Pump Stationary

def opposite (p q : Point) := p.1 % 2 ≠ q.1 % 2
def total (p q : Point) := p.1 + p.2 + q.1 + q.2

def Average (f : Model) (d : Int) : Prop :=
  ∀ i p q, opposite p q → opposite (f i p) (f i q) ∧
    total (f i p) (f i q) = total p q + 2 - d * (([i].count 0 : Nat) : Int)

variable {P : Rules} {f : Model} {d : Int}

theorem Average.word (h : Average f d) (w : W) (p q : Point) (ho : opposite p q) :
    total (play f w p) (play f w q) = total p q + 2*(w.length : Int) -
      d * (w.count 0 : Int) := by
  induction w generalizing p q with
  | nil => simp [play]
  | cons i w ih =>
    obtain ⟨he,hl⟩ := h i p q ho
    rw [play,play,ih _ _ he,hl]
    have hc : (i::w).count 0 = [i].count 0 + w.count 0 := by
      rw [List.count_cons,List.count_cons,List.count_nil]; omega
    rw [hc,Int.natCast_add,Int.mul_add]
    simp only [List.length_cons,Int.natCast_add,Int.natCast_one,Int.mul_add]
    omega

theorem by_average (h : Valid P f) (ha : Average f d) (hd : 2 < d) : HasClass P .I := by
  have multiple (n : Nat) (hn : TokenLength P zero n) : d ∣ 2*(n : Int) := by
    obtain ⟨w,rfl,hw⟩ := hn
    have he := ha.word w (0,0) (1,0) (by unfold opposite; decide)
    rw [h.id hw,h.id hw] at he
    exact ⟨(w.count 0 : Int),by omega⟩
  apply Binary.classI
  intro hp
  obtain ⟨n,hn,hn'⟩ := (pulse_iff_consecutive P).mp hp
  have he := Int.dvd_sub (multiple _ hn') (multiple _ hn)
  rw [show 2*((n+1 : Nat) : Int) - 2*(n : Int) = 2 by omega] at he
  have := Int.le_of_dvd (by decide : (0 : Int) < 2) he
  omega

def linear : Triple := ([0,0,1],[2,2],[1])
def same : Triple := ([0,1,0],[2],[1,1])

def trans : Model
  | 0,p => (p.1-1,p.2-1)
  | 1,p => (p.1,p.2+1)
  | 2,p => (p.1+1,p.2)

def piece : Model
  | 0,p => if p.1 % 2 = 0 then (p.1+1,p.2+1) else (p.1-3,p.2-2)
  | 1,p => (p.1+1,p.2)
  | 2,p => (p.1,p.2+1)

theorem trans_valid : Valid (table linear) trans := by
  intro i x p
  match i with
  | 0 | 1 | 2 => cases x <;>
      simp [trans,table,linear,digit,play,stripe] <;> omega

theorem piece_valid : Valid (table same) piece := by
  intro i x p
  match i with
  | 0 | 1 | 2 => cases x <;>
      simp [piece,table,same,digit,play,stripe] <;> grind

theorem linear_class : HasClass (table linear) .I := by
  apply by_average trans_valid (d := 6) _ (by decide)
  intro i p q ho
  match i with
  | 0 | 1 | 2 => simp [opposite,total,trans] at * <;> omega

theorem same_class : HasClass (table same) .I := by
  apply by_average piece_valid (d := 5) _ (by decide)
  intro i p q ho
  match i with
  | 0 | 1 | 2 =>
    simp [opposite,total,piece] at *
    <;> grind

end ClockSpectra.RadixThree
