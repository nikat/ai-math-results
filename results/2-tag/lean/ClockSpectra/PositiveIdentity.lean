import ClockSpectra.Exceptional

/-!
# A positive identity for AB, C, BAAB by deleting five-token blocks

Compute sections on positive words. At each step delete any of the five
rotations of CBABA. Only the rotation test, parity and the two stripes
are needed. No signed spelling or presentation of the group is involved.
-/
namespace ClockSpectra.Exceptional
open Pump Profile

def popFive (w : W) := if w.take 5 ∈ rotations then w.drop 5 else w
def trim : W → W
  | [] => []
  | i::w => popFive (i :: trim w)

theorem trim_ok (w : W) (p) : feed T ((trim w).flatMap T) p = feed T (w.flatMap T) p := by
  have pop (v : W) (q) : feed T ((popFive v).flatMap T) q = feed T (v.flatMap T) q := by
    unfold popFive
    split
    next h =>
      conv => rhs; rw [← List.take_append_drop 5 v]
      rw [List.flatMap_append,feed_join,Lift.feed_zero (rotation_id _ h)]
    next => rfl
  induction w generalizing p with
  | nil => rfl
  | cons i w ih =>
    rw [trim,pop,List.flatMap_cons,List.flatMap_cons,feed_join,feed_join,ih]

def positiveTest : Nat → W → Bool
  | 0,w => w.isEmpty
  | n+1,w => let u := w.flatMap T
             !parity u && [false,true].all fun x => positiveTest n (trim (stripe x u))

theorem positive_ok {n : Nat} {w : W} (h : positiveTest n w = true) (p) :
    feed T (w.flatMap T) p = p := by
  induction n generalizing w p with
  | zero =>
    simp [positiveTest] at h
    subst w
    exact Lift.feed_zero (realizes_nil T) _
  | succ n ih =>
    simp only [positiveTest,Bool.and_eq_true,Bool.not_eq_true'] at h
    cases p with
    | nil => rfl
    | cons x p =>
      have he := ih (List.all_eq_true.mp h.2 x (by cases x <;> simp)) p
      rw [trim_ok] at he
      rw [feed,h.1,Bool.xor_false,sweep_stripe,he]

def positive : W :=
  let s := "ABCCCCCCBABBBBBBBBBCCCCCCBABBBBBBBBBCCCCCCBABBBBBBBBCCCBAACCCACCCAACCB" ++
    "ABCCBABCCBCCCCBBBBABBBBBBBBBCCCCCCBABBBBBCBCCBBABABBBBACCCACCCCCBCCBCC" ++
    "BBACAABABABAABCB"
  s.toList.map fun c => if c = 'A' then 0 else if c = 'B' then 1 else 2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 10000 in
theorem positive_verified : positive.length = 156 ∧ positiveTest 3 positive = true := by
  decide +kernel

theorem positive_length : TokenLength T zero 156 :=
  ⟨positive,positive_verified.1,zero_of_feed (positive_ok positive_verified.2)⟩

theorem positive_pulse : ProgramLength T pulse 311 := by
  have many (j : Nat) : TokenLength T zero (j*5) := by
    induction j with
    | zero => exact identity_length_zero T
    | succ j ih =>
      rw [Nat.succ_mul]
      exact identity_length_add ih ⟨five,rfl,basic⟩
  exact (interleaving T true zero 311).mpr ⟨155,rfl,many 31,positive_length⟩

theorem positive_class : HasClass T .II :=
  of_pulse ((spectrum_iff_length T _).mpr ⟨_,positive_pulse⟩)

end ClockSpectra.Exceptional
