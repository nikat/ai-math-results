import HeapBounds.AdaptivePrices
import HeapBounds.StakeWitness

namespace HeapBounds.Truncation.Concrete.Count.Adaptive
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! One counter for eligibility and three for the completion and first
two high prices. All divisions are checked at the leaves. -/
open Stake (V Slot Game)

def fee : Slot → Pay
  | .mass => one
  | .rate false false => run 0
  | .rate false true => run 1
  | .rate true false => run 2
  | .rate true true => fun _ => 0

def divide (n : ℕ) (x : Part) : Option ℕ :=
  let y := n*x.num / x.den
  if Nat.beq (y*x.den) (n*x.num) then some y else none

theorem divide_ok {n y : ℕ} {x : ℝ} {v : Value x} (h : divide n v.part = some y) :
    (y:ℝ) = n*x := by
  unfold divide at h
  dsimp only at h
  split at h
  · rename_i he
    cases h
    conv_rhs => rw [← v.valid,Part.val,mul_div_assoc']
    rw [eq_div_iff (by exact_mod_cast v.part.pos.ne')]
    exact_mod_cast Nat.beq_eq.mp he
  · contradiction

def charges (x : thirtyOne.Known) (n : ℕ) : Option V :=
  match divide n (High.upValue 0 (.inl x)).part, divide n (High.upValue 1 (.inl x)).part,
      divide n (High.upValue 2 (.inl x)).part with
  | some a, some b, some c => some ⟨n,a,b,c,0⟩
  | _,_,_ => none

theorem charge_ok (q : Slot) {x : thirtyOne.Known} {n : ℕ} {v : V} (h : charges x n = some v) :
    V.val q v = n * fee q x := by
  unfold charges at h
  split at h
  · rename_i a b c ha hb hc
    cases h
    rcases q with _ | ⟨_|_,_|_⟩
    · simp [V.val,V.read,fee,one]
    · exact divide_ok (v:=High.upValue 0 _) ha
    · exact divide_ok (v:=High.upValue 1 _) hb
    · exact divide_ok (v:=High.upValue 2 _) hc
    · simp [V.val,V.read,fee]
  · contradiction

def select : ∀ x, Game (onWinner x)
  | .inl (.d _ _) => Game.point _
  | .inr (.u _ _) => Game.fair (Game.point _) (Game.point _)
  | .inl (.e _ _ _) | .inr (.q _ _) => Game.point none

def awardWinner (x : thirtyOne.S) (n : ℕ) :=
  (select x).run V.add (fun z m => match z with
  | some y => charges y m
  | none => some V.zero) n

def awardLoser (x : thirtyOne.S) (n : ℕ) :=
  (Stake.level31.low true x).run V.add (fun z m => match z with
  | .inl y => if right31 y then charges (asKnown thirtyOne default31 y) m else some V.zero
  | .inr _ => some V.zero) n

theorem winner_ok (q : Slot) (x : thirtyOne.S) (n : ℕ) (v : V)
    (h : awardWinner x n = some v) : V.val q v = n * winner (fee q) x := by
  refine (select x).ok _ _ (V.read_add q) ?_ h
  intro z m y e
  cases z
  · cases e
    simp [receive]
  · exact charge_ok q e

theorem loser_ok (q : Slot) (x : thirtyOne.S) (n : ℕ) (v : V)
    (h : awardLoser x n = some v) : V.val q v = n * loser (fee q) x := by
  refine (Stake.level31.low true x).ok _ _ (V.read_add q) ?_ h
  intro z m y e
  cases z with
  | inr =>
    cases e
    simp [taken]
  | inl t =>
    cases ht : right31 t
    · simp [ht] at e
      subst y
      simp [taken,gated,ht]
    · simp [ht] at e
      rw [taken,gated,ite_eq_left ht]
      exact charge_ok q e

end
end HeapBounds.Truncation.Concrete.Count.Adaptive
