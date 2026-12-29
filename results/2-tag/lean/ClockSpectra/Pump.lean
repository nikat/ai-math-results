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
abbrev Node := W × List Bool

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

def step (P : Rules) (n : Node) := (run P n.1 n.2,feed P n.1 n.2)
def chain (P : Rules) : Nat → Node → List Node
  | 0, _ => []
  | n+1, u => u :: chain P n (step P u)

def valid (P : Rules) (w : W) (p : List Bool) (n : Nat) : Bool :=
  let u := run P w p
  let v := u.drop w.length
  let start := (v,feed P w p)
  let S := chain P n start
  u == w ++ v && decide (start ∈ S) &&
    S.all (fun e => !e.1.isEmpty && decide (step P e ∈ S))

theorem valid_sound {P : Rules} {w : W} {p : List Bool} {n : Nat}
    (h : valid P w p n = true) : ¬Bounded P w := by
  let v := (run P w p).drop w.length
  let start := (v,feed P w p)
  let S := chain P n start
  have h' : (run P w p = w ++ v ∧ start ∈ S) ∧
      ∀ e ∈ S, e.1 ≠ [] ∧ step P e ∈ S := by
    simpa only [valid,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,
      Bool.not_eq_true',List.isEmpty_eq_false_iff,decide_eq_true_eq] using h
  have paths (k : Nat) : ∃ q u t, k ≤ u.length ∧ run P w q = u ∧
      run P u p = u ++ t ∧ (t,feed P u p) ∈ S := by
    induction k with
    | zero => exact ⟨[],w,v,Nat.zero_le _,rfl,h'.1⟩
    | succ k ih =>
      obtain ⟨q,u,t,hg,hu,he,hs⟩ := ih
      obtain ⟨ht,hn⟩ := h'.2 _ hs
      have hp : 0 < t.length := List.length_pos_iff.mpr ht
      refine ⟨q++p,u++t,run P t (feed P u p),?_,?_,?_,?_⟩
      · rw [List.length_append]; omega
      · rw [NonErase.chain,hu,he]
      · rw [run_append,he]
      · rw [feed_join]; exact hn
  rintro ⟨N,hN⟩
  obtain ⟨q,u,t,hg,hu,_⟩ := paths (N+1)
  specialize hN q
  rw [hu] at hN
  omega

end ClockSpectra.Pump

namespace ClockSpectra.Pump
open Profile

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
