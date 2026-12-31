import ClockSpectra.BlockGrowth
import ClockSpectra.ClosedSingleton

/-!
# Growth certificates for arbitrary ternary rules

One input block must append a nonempty factor. The output of the
preceding word drives that factor. A finite orbit of pairs certifies
that the appended factors never vanish.
-/
namespace ClockSpectra.Pump
open Profile
abbrev W := List (Fin 3)

def back (P : Rules) : Rules := fun i => (P i).reverse

theorem reverse_step (P : Rules) (w : W) (x : Bool) :
    sweep (back P) (x ^^ (!parity w)) w.reverse = (sweep P x w).reverse := by
  induction w generalizing x with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons,sweep_append,show parity w.reverse = parity w by simp [parity],
      parity_cons,Bool.not_not,Bool.xor_assoc,Bool.xor_self,Bool.xor_false]
    have hs := ih (!x)
    rw [show ((!x) ^^ (!parity w)) = (x ^^ parity w) by simp] at hs
    rw [hs]
    cases x <;> simp [sweep,back]

theorem reverse_run (P : Rules) (w : W) (xs : List Bool) :
    ∃ ys, run (back P) w.reverse xs = (run P w ys).reverse := by
  induction xs generalizing w with
  | nil => exact ⟨[],rfl⟩
  | cons x xs ih =>
    let y := x ^^ (!parity w)
    obtain ⟨ys,hy⟩ := ih (sweep P y w)
    have h := reverse_step P w y
    rw [show (y ^^ (!parity w)) = x by simp [y]] at h
    exact ⟨y::ys,by rw [run,h,run,hy]⟩

theorem reverse_bounded (P : Rules) (h : ∀ w, Bounded P w) (w : W) : Bounded (back P) w := by
  obtain ⟨N,hn⟩ := h w.reverse
  refine ⟨N,fun xs => ?_⟩
  obtain ⟨ys,hy⟩ := reverse_run P w.reverse xs
  rw [List.reverse_reverse] at hy
  rw [hy,List.length_reverse]
  exact hn _

theorem feed_join (P : Rules) (u v : W) (p : List Bool) :
    feed P (u ++ v) p = feed P v (feed P u p) := by
  induction p generalizing u v with
  | nil => rfl
  | cons x p ih => simp only [feed,parity_append,sweep_append,ih,Bool.xor_assoc]

def physical (P : Rules) : BlockAction (Fin 3) :=
  ⟨run P,feed P,fun _ => rfl,run_nil_word P,NonErase.chain P,run_append P,feed_join P⟩

def valid (P : Rules) (w : W) (p : List Bool) (n : Nat) : Bool :=
  (physical P).trail w ((run P w p).drop w.length) p n

theorem valid_sound {P : Rules} {w : W} {p : List Bool} {n : Nat}
    (h : valid P w p n = true) : ¬Bounded P w :=
  (physical P).trail_sound h

def connected (P : Rules) : Bool :=
  (Prune.letters 3).all fun i => (Prune.letters 3).all fun j =>
    decide (i = j ∨ j ∈ P i) || (P i).any fun k => decide (j ∈ P k)

theorem all_bounded {P : Rules} (h : connected P = true) (hp : spectrum P pulse) :
    ∀ w, Bounded P w := by
  obtain ⟨w,hw⟩ := hp
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil w (Binary.pulse_word hw)
  have hbi := bounded_letters.mp hw.1 i hi
  intro v
  refine bounded_letters.mpr (fun j _ => ?_)
  have hij := List.all_eq_true.mp (List.all_eq_true.mp h _ (Prune.mem_letters i)) _
    (Prune.mem_letters j)
  rcases Bool.or_eq_true_iff.mp hij with hc|hc
  · rcases of_decide_eq_true hc with rfl|hj
    · assumption
    · exact bounded_closed hbi hj
  · obtain ⟨k,hk,hj⟩ := List.any_eq_true.mp hc
    exact bounded_closed (bounded_closed hbi hk) (of_decide_eq_true hj)

structure ProofData where
  rev : Bool
  word : W
  bits : List Bool
  count : Nat

def test (P : Rules) (d : ProofData) : Bool :=
  connected P && valid (if d.rev then back P else P) d.word d.bits d.count

theorem test_sound {P : Rules} {d : ProofData} (h : test P d = true) : HasClass P .I := by
  apply Binary.classI
  intro hp
  obtain ⟨hc,hv⟩ := Bool.and_eq_true_iff.mp h
  have hb := all_bounded hc hp
  apply valid_sound hv
  split
  · exact reverse_bounded _ hb _
  · exact hb _

end ClockSpectra.Pump
