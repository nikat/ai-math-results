import ClockSpectra.OddSinkCore

/-!
One copy of the upper letter in each stripe. The lower incidence
matrix has rows (a,b), (c,e) and the upper production contributes u,v.
The statistic is the sum of the coordinates of the lower count column
after subtracting the stationary response to the upper count and
clearing the denominator det(2I-D), with D the lower transpose.
-/
namespace ClockSpectra.OddSink
open Profile Pump Stationary

structure Data where
  a : Int
  b : Int
  c : Int
  e : Int
  u : Int
  v : Int

def data (P : Rules) : Data :=
  ⟨(P 1).count 1,(P 1).count 2,(P 2).count 1,(P 2).count 2,
    (P 0).count 1,(P 0).count 2⟩

namespace Data
variable (r : Data)

def det := r.a * r.e - r.b * r.c
def den := (2 - r.a) * (2 - r.e) - r.b * r.c
def extra := (2 - r.e + r.b) * r.u + (2 - r.a + r.c) * r.v

def cert : Cert :=
  ⟨(-r.extra,r.den,r.den),
   (r.den * (r.u+r.v) - 2*r.extra,r.den * (r.a+r.b),r.den * (r.c+r.e)),
   -(r.a+r.e),r.det,0,0,1,0,0⟩

theorem first :
    -r.extra * 2 + r.den * r.u + r.den * r.v = r.cert.g.1 ∧
    r.cert.g.1 * 2 + r.cert.g.2.1 * r.u + r.cert.g.2.2 * r.v =
      -r.cert.t * r.cert.g.1 - r.cert.d * (-r.extra) := by
  simp only [cert,den,det,extra]
  constructor <;> grind

theorem second :
    -r.extra * 0 + r.den * r.a + r.den * r.b = r.cert.g.2.1 ∧
    r.cert.g.1 * 0 + r.cert.g.2.1 * r.a + r.cert.g.2.2 * r.b =
      -r.cert.t * r.cert.g.2.1 - r.cert.d * r.den := by
  simp only [cert,det]
  constructor <;> grind

theorem third :
    -r.extra * 0 + r.den * r.c + r.den * r.e = r.cert.g.2.2 ∧
    r.cert.g.1 * 0 + r.cert.g.2.1 * r.c + r.cert.g.2.2 * r.e =
      -r.cert.t * r.cert.g.2.2 - r.cert.d * r.den := by
  simp only [cert,det]
  constructor <;> grind
end Data

theorem sum_counts (f : Vector) (w : W) :
    sum f w = f.1 * (w.count 0 : Int) + f.2.1 * (w.count 1 : Int) +
      f.2.2 * (w.count 2 : Int) := by
  induction w with
  | nil => simp [sum]
  | cons i w ih =>
    rw [sum,ih,List.count_cons,List.count_cons,List.count_cons]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp [atIndex,Int.mul_add] <;> omega

variable {P : Rules}

theorem local_rule (h0 : (P 0).count 0 = 2) (h1 : (P 1).count 0 = 0)
    (h2 : (P 2).count 0 = 0) : Local P (data P).cert := by
  intro i
  rw [sum_counts,sum_counts]
  refine ⟨?_,?_,Int.one_dvd _⟩
  · match i with
    | 0 => rw [h0]; exact (data P).first.1
    | 1 => rw [h1]; exact (data P).second.1
    | 2 => rw [h2]; exact (data P).third.1
  · match i with
    | 0 => rw [h0]; exact (data P).first.2
    | 1 => rw [h1]; exact (data P).second.2
    | 2 => rw [h2]; exact (data P).third.2

abbrev Shape (P : Rules) : Prop :=
  (stripe false (P 0)).count 0 = 1 ∧ (stripe true (P 0)).count 0 = 1 ∧
  (P 1).count 0 = 0 ∧ (P 2).count 0 = 0 ∧
  0 < (data P).den ∧ 0 < (data P).extra ∧ (data P).det % 2 = 1

def check (P : Rules) : Bool := decide (Shape P)

theorem check_sound (h : check P = true) : HasClass P .I := by
  obtain ⟨hl,hr,h1,h2,hd,hs,ho⟩ := of_decide_eq_true h
  have h0 := Binary.count_stripe 0 (P 0)
  have first : (P 0).count 0 = 2 := by omega
  apply class_of_stats hd hs rfl (local_rule first h1 h2) ho
  intro i
  have he := Binary.count_stripe 0 (P i)
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;> omega

end ClockSpectra.OddSink

namespace ClockSpectra.OddSink
open Profile

variable {P : Rules}

theorem denominator_positive (hp : Prune.Proper P) (ho : (data P).det % 2 = 1) :
    0 < (data P).den := by
  have hm := Int.ofNat_le.mpr (hp.2 1 2 (by decide))
  unfold Prune.gap at hm
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_sub (hp.1 1),Int.natCast_sub (hp.1 2)] at hm
  have hn : 0 ≤ (data P).den := Int.sub_nonneg_of_le hm
  have eq (r : Data) : r.den = 4 - 2*r.a - 2*r.e + r.det := by
    unfold Data.den Data.det
    grind
  rw [eq] at hn ⊢
  omega

theorem extra_positive (hp : Prune.Proper P) (hd : 0 < (data P).den)
    (h0 : (P 0).count 0 = 2) (he : P 0 ≠ [0,0]) : 0 < (data P).extra := by
  let r := data P
  have ha : r.a ≤ 2 := Int.ofNat_le.mpr (hp.1 1)
  have hb : 0 ≤ r.b := Int.natCast_nonneg _
  have hc : 0 ≤ r.c := Int.natCast_nonneg _
  have hj : r.e ≤ 2 := Int.ofNat_le.mpr (hp.1 2)
  have hu : 0 ≤ r.u := Int.natCast_nonneg _
  have hv : 0 ≤ r.v := Int.natCast_nonneg _
  have hs : 0 < (2-r.a)*(2-r.e) := by
    have hm := Int.mul_nonneg hb hc
    change 0 < (2-r.a)*(2-r.e) - r.b*r.c at hd
    omega
  have h1 : 0 < 2-r.a+r.c := by
    by_cases e : 2-r.a = 0
    · rw [e,Int.zero_mul] at hs; omega
    · omega
  have h2 : 0 < 2-r.e+r.b := by
    by_cases e : 2-r.e = 0
    · rw [e,Int.mul_zero] at hs; omega
    · omega
  have hout : 0 < r.u ∨ 0 < r.v := by
    apply Classical.byContradiction
    intro h
    have all (i : Letter) (hi : i ∈ P 0) : i = 0 := by
      have hh := List.count_pos_iff.mpr hi
      rcases (by decide : ∀ j : Letter, j = 0 ∨ j = 1 ∨ j = 2) i with rfl|rfl|rfl
      · rfl
      · exact False.elim (h (.inl (Int.ofNat_lt.mpr hh)))
      · exact False.elim (h (.inr (Int.ofNat_lt.mpr hh)))
    have hl := List.count_eq_length.mpr (fun i hi => (all i hi).symm)
    rw [h0] at hl
    apply he
    exact List.eq_replicate_iff.mpr ⟨hl.symm,all⟩
  change 0 < (2-r.e+r.b)*r.u + (2-r.a+r.c)*r.v
  rcases hout with h|h
  · have := Int.mul_pos h2 h
    have := Int.mul_nonneg (Int.le_of_lt h1) hv
    omega
  · have := Int.mul_pos h1 h
    have := Int.mul_nonneg (Int.le_of_lt h2) hu
    omega

/-- In the residual problem, oddness and the proper-minor inequalities
already force positivity of the two quantities used by the checker. -/
theorem check_complete (hp : Prune.Proper P) (he : P 0 ≠ [0,0])
    (hl : (stripe false (P 0)).count 0 = 1) (hr : (stripe true (P 0)).count 0 = 1)
    (h1 : (P 1).count 0 = 0) (h2 : (P 2).count 0 = 0)
    (ho : (data P).det % 2 = 1) : check P = true := by
  have hd := denominator_positive hp ho
  have hs := Binary.count_stripe 0 (P 0)
  have h0 : (P 0).count 0 = 2 := by omega
  exact decide_eq_true (show Shape P from
    ⟨hl,hr,h1,h2,hd,extra_positive hp hd h0 he,ho⟩)

end ClockSpectra.OddSink
