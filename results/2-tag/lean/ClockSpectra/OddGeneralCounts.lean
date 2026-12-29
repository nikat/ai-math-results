import ClockSpectra.OddGeneralApprox
import ClockSpectra.OddSink

/-!
# Finite-depth divisibility for lower products

Matching two more levels gains one factor of two in the first
statistic. The split condition on the upper production is unnecessary
here, since only lower products are being compared.
-/
namespace ClockSpectra.OddGeneral
open Profile hiding child
open Pump Stationary OddSink

def stat (f : Stationary.Vector) (u v : W) : Int := sum f u - sum f v

variable {P : Rules} {c : Cert} {u v : W} {n : Nat}

theorem Agree.weaken (h : Agree P n u v) {m : Nat} (hm : m ≤ n) : Agree P m u v :=
  fun p hp => h p (by omega)

theorem split_diff (hc : Local P c) (u v : W) :
    stat c.f (child P false u) (child P false v) +
      stat c.f (child P true u) (child P true v) = stat c.g u v ∧
    stat c.g (child P false u) (child P false v) +
      stat c.g (child P true u) (child P true v) =
        -c.t * stat c.g u v - c.d * stat c.f u v := by
  have hu := Stationary.split hc u
  have hv := Stationary.split hc v
  unfold stat
  rw [Int.mul_sub,Int.mul_sub]
  constructor <;> omega

def Doubles (P : Rules) := ∀ w : W, (w.flatMap P).count 0 = 2 * w.count 0

theorem doubles_of_counts (h0 : (P 0).count 0 = 2) (h1 : (P 1).count 0 = 0)
    (h2 : (P 2).count 0 = 0) : Doubles P := by
  intro w
  induction w with
  | nil => rfl
  | cons i w ih =>
    rw [List.flatMap_cons,List.count_append,ih,List.count_cons]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl|rfl|rfl <;>
      simp [h0,h1,h2] <;> omega

theorem lower_child (hc : Doubles P) (hu : u.count 0 = 0) (x : Bool) :
    (child P x u).count 0 = 0 := by
  have he := Binary.count_stripe 0 (u.flatMap P)
  rw [hc,hu] at he
  unfold child
  cases x <;> omega

theorem equal_diff {d s : Int} (hc : Doubles P) (hu : u.count 0 = 0) (hv : v.count 0 = 0)
    (h : Agree P (n+1) u v) :
    stat (-s,d,d) (child P false u) (child P false v) =
      stat (-s,d,d) (child P true u) (child P true v) := by
  have hp : parity (u.flatMap P) = parity (v.flatMap P) := h [] (by simp)
  have h1 := balanced d s (show (stripe false (u.flatMap P)).count 0 =
      (stripe true (u.flatMap P)).count 0 from
        (lower_child hc hu false).trans (lower_child hc hu true).symm)
  have h2 := balanced d s (show (stripe false (v.flatMap P)).count 0 =
      (stripe true (v.flatMap P)).count 0 from
        (lower_child hc hv false).trans (lower_child hc hv true).symm)
  unfold Balanced at h1 h2
  rw [hp] at h1
  unfold stat child
  omega

theorem lower_congr {d s : Int} (hf : c.f = (-s,d,d)) (hc : Local P c)
    (ht : Doubles P) (hd : c.d % 2 = 1) (n : Nat)
    (hu : u.count 0 = 0) (hv : v.count 0 = 0) (h : Agree P (2*n) u v) :
    (2 : Int)^n ∣ stat c.f u v := by
  induction n generalizing u v with
  | zero => simp
  | succ n ih =>
    have aux {a b : W} (ha : a.count 0 = 0) (hb : b.count 0 = 0)
        (hg : Agree P (2*n+1) a b) : (2 : Int)^(n+1) ∣ stat c.g a b := by
      have eq := equal_diff (d := d) (s := s) ht ha hb hg
      rw [←hf] at eq
      rw [←(split_diff hc a b).1,←eq,←Int.two_mul,Int.pow_succ,Int.mul_comm]
      exact Int.mul_dvd_mul_left _ (ih (lower_child ht ha false)
        (lower_child ht hb false) (hg.step false))
    apply lift_odd hd (ih hu hv (h.weaken (by omega)))
    have he := (split_diff hc u v).2
    rw [show c.d * stat c.f u v = -c.t * stat c.g u v -
        (stat c.g (child P false u) (child P false v) +
          stat c.g (child P true u) (child P true v)) by omega]
    have h' : Agree P (2*n+1+1) u v := h.weaken (by omega)
    exact Int.dvd_sub (Int.dvd_mul_of_dvd_right (aux hu hv (h.weaken (by omega))))
      (Int.dvd_add (aux (lower_child ht hu false) (lower_child ht hv false) (h'.step false))
        (aux (lower_child ht hu true) (lower_child ht hv true) (h'.step true)))

theorem sum_sub (f : Stationary.Vector) (u w : W) :
    sum f (sub 0 u w) = sum f w - (sum f [0] - sum f u) * (w.count 0 : Int) := by
  induction w with
  | nil => simp [sub,sum]
  | cons i w ih =>
    change sum f ((if i = 0 then u else [i]) ++ sub 0 u w) = _
    rw [sum_append,ih,List.count_cons]
    by_cases hi : i = 0 <;> simp [hi,sum,Int.mul_add] <;> omega

/-- All identities satisfy the same linear congruence, with one slope
at each fixed precision. -/
theorem slope {d s : Int} (hf : c.f = (-s,d,d)) (hc : Local P c)
    (ht : Doubles P) (hd : c.d % 2 = 1) {w : W} (hw : IdWord P w)
    (ho : w.count 0 % 2 = 1) (n : Nat) :
    ∃ L : Int, ∀ v : W, IdWord P v →
      (2 : Int)^n ∣ sum c.f v - L * (v.count 0 : Int) := by
  obtain ⟨k,hk⟩ := iterate_agrees hw ho (2*n)
  let u := iterate 0 w k
  have h : Agree P (2*n) [0] u := hk k (by omega)
  refine ⟨sum c.f [0] - sum c.f u,fun v hv => ?_⟩
  have he : Agree P (2*n) (sub 0 u v) [] := by
    intro p hp
    rw [←sub_agree h v p hp]
    exact (hv.2 p).trans ((realizes_nil P).2 p).symm
  have hu : (sub 0 u v).count 0 = 0 :=
    List.count_eq_zero.mpr (sub_omit (iter_omit 0 w k) v)
  have eq := lower_congr hf hc ht hd n hu rfl he
  rw [stat,sum_sub,show sum c.f [] = 0 from rfl,Int.sub_zero] at eq
  exact eq

theorem slope_doubles (ht : Doubles P) (hc : Local P c) {L : Int}
    (hs : ∀ v : W, IdWord P v → (2 : Int)^n ∣ sum c.f v - L * (v.count 0 : Int))
    {w : W} (hw : IdWord P w) : (2 : Int)^n ∣ sum c.g w - 2 * sum c.f w := by
  have h := Int.dvd_add (hs _ (child_id hw false)) (hs _ (child_id hw true))
  have e : (child P false w).count 0 + (child P true w).count 0 = 2*w.count 0 :=
    (Binary.count_stripe 0 (w.flatMap P)).trans (ht w)
  rw [show ∀ a b d f : Int, a-b+(d-f)=a+d-(b+f) by intros; omega,
      (Stationary.split hc w).1,←Int.mul_add,←Int.natCast_add,
      e,Int.natCast_mul,show ((2 : Nat) : Int) = 2 by rfl,Int.mul_left_comm L] at h
  have h' : (2 : Int)^n ∣ 2 * (sum c.f w - L * (w.count 0 : Int)) :=
    Int.dvd_mul_of_dvd_right (hs _ hw)
  rw [Int.mul_sub] at h'
  have eq := Int.dvd_sub h h'
  rwa [show ∀ a b d : Int, a-b-(d-b)=a-d by intros; omega] at eq

end ClockSpectra.OddGeneral

