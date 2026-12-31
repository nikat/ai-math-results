import MSSC.ExactPools
import MSSC.ExactScan

/-! Capped deterministic search. Primes occur only in the proof
of contraction. The scan itself tries consecutive integers. -/
namespace MSSC.ExactFilter
open Joint

def test (D A m Q : Nat) (g P : Pool) (rest : List Pool) (q : Nat) : Option Nat :=
  if m * count (Q*q) P ≤ A * P.cap then some (value (Q*q) (flatten D (g::P::rest)))
  else none

def pick (D B A m Q u : Nat) (g P : Pool) (rest : List Pool) : Nat :=
  ((scan (test D A (m*u) Q g P rest) (limit (B*u))).getD (0,0)).1

theorem pick_spec {D B A m Q u : Nat} {g P : Pool} {rest : List Pool}
    (h : Bound D B A m Q (g::P::rest)) (move : Moving P) (hb : 0 < B) (hu : 0 < u) :
    let p := pick D B A m Q u g P rest
    (0 < p ∧ p ≤ limit (B*u)) ∧
    m*u * count (Q*p) P ≤ A * P.cap ∧
    Bound D B A (m*u) (Q*p) (g::rest) := by
  let ps := g::P::rest
  let f := test D A (m*u) Q g P rest
  let score := fun q => value (Q*q) (flatten D ps)
  obtain ⟨q,⟨lo,hi⟩,good⟩ := average Q hb hu _ (h.small.valid D)
  have cap := (h.step good).report (P:=P) (by simp) move
  have pass : f q = some (score q) := ite_eq_left cap
  obtain ⟨p,x,win,le⟩ := scan_le lo hi pass
  obtain ⟨range,done⟩ := scan_mem win
  have eq : pick D B A m Q u g P rest = p := by
    unfold pick
    change ((scan f (limit (B*u))).getD (0,0)).1 = p
    rw [win]; rfl
  rw [eq]
  unfold f test at done
  split at done
  next accept =>
    have cmp : score p ≤ score q := Nat.le_trans (Nat.le_of_eq (Option.some.inj done)) le
    obtain ⟨k,off⟩ := value_offset D ps
    unfold score at cmp
    rw [off,off] at cmp
    have better := Nat.le_of_add_le_add_right cmp
    have next := h.step (Nat.le_trans (Nat.mul_le_mul_left u better) good)
    exact ⟨range,accept,next.sublist (.cons_cons _ (.cons _ (.refl _)))⟩
  next => contradiction

end MSSC.ExactFilter
