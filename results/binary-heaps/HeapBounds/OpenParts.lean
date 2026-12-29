import HeapBounds.OpenMatrix

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Bounded replay size by checking four disjoint groups of tokens. -/
open Stake (V Slot)

def key : Token → ℕ
  | .held i => min 34 i
  | _ => 35

variable (more : Bool) (s : Family)

def range (l r : ℕ) := Stake.tokens.run V.add (fun t n =>
  if l ≤ key t ∧ key t < r then (Stake.outputLaw t).run V.add (invest more s) n
  else some V.zero) Stake.seed

def weighted (q : Slot) (x : thirtyOne.S) := funds s x * value s (tariff more q) x

def part (q : Slot) (l r : ℕ) (t : Token) :=
  if l ≤ key t ∧ key t < r then (output t).eval (weighted more s q) else 0

def Charged (l r : ℕ) (v : V) : Prop :=
  ∀ q, V.val q v = Stake.seed * token.eval (part more s q l r)

def rangeTest (l r : ℕ) (v : V) := Stake.check (range more s l r) fun x => x.same v

theorem charge_range {l r : ℕ} {v : V} (h : rangeTest more s l r v = true) :
    Charged more s l r v := by
  obtain ⟨x,he,hx⟩ := Stake.witness (x:=range more s l r) (p:=fun z => z.same v) h
  intro q
  rw [← V.eq hx]
  refine Stake.tokens.ok _ _ (V.read_add _) ?_ he
  intro t k y e
  by_cases a : l ≤ key t ∧ key t < r
  · simp only [part,a] at e ⊢
    exact (Stake.outputLaw t).ok _ _ (V.read_add _) (invest_ok more s q) e
  · simp only [part,a,ite_false] at e ⊢
    cases e
    simp

theorem join {l m r : ℕ} (hl : l ≤ m) (hr : m ≤ r) {v w : V}
    (x : Charged more s l m v) (y : Charged more s m r w) : Charged more s l r (v.add w) := by
  intro q
  have e (t : Token) : part more s q l m t + part more s q m r t = part more s q l r t := by
    unfold part
    split_ifs <;> first | omega | simp
  rw [V.read_add,x q,y q,← mul_add,← Dist.add,funext e]

theorem complete {v : V} (h : Charged more s 0 36 v) (q : Slot) :
    V.val q v = scale s * measure s (tariff more q) := by
  have e (t : Token) : part more s q 0 36 t = (output t).eval (weighted more s q) := by
    have k : key t < 36 := by cases t <;> simp [key]
    simp [part,k]
  rw [h q,funext e,← mean]
  rfl

theorem tested {v : V} (h : Charged more s 0 36 v) (q : Slot)
    (a d : ℕ) (p : 0 < d) (e : v.read q * d = scale s * a) :
    measure s (tariff more q) = (a:ℝ)/d := by
  have hs : (scale s:ℝ) ≠ 0 := by
    cases s <;> norm_num [scale,Stake.seed]
  apply mul_left_cancel₀ hs
  rw [← complete more s h q,mul_div_assoc',eq_div_iff (by exact_mod_cast p.ne')]
  unfold V.val
  exact_mod_cast e

end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
