import HeapBounds.StakeFirst

namespace HeapBounds.Truncation.Concrete.Stake
open Boundary
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

/-! The second pass is partitioned by the input token. Consecutive intervals
are recombined additively before normalizing into conditional probabilities. -/

def key : Token → ℕ
  | .held i => min 34 i
  | _ => 35

def range (l r : ℕ) := tokens.run V.add (fun t n =>
   if l ≤ key t ∧ key t < r then (outputLaw t).run V.add (pay bank) n else some V.zero) seed

def paid (b i : Bool) (l r : ℕ) (t : Token) :=
  if l ≤ key t ∧ key t < r then (output t).eval (toll b i) else 0

def Charged (l r : ℕ) (v : V) : Prop :=
  ∀ b i, V.val (.rate b i) v = seed * token.eval (paid b i l r)

def rangeTest (l r : ℕ) (v : V) : Bool :=
  check (range l r) fun x => x.same v

theorem charge {l r : ℕ} {v : V} (h : rangeTest l r v = true) : Charged l r v := by
  obtain ⟨x,he,hx⟩ := witness (x:=range l r) (p:=fun z => z.same v) h
  intro b i
  rw [← V.eq hx]
  refine tokens.ok _ _ (V.read_add _) ?_ he
  intro t k y e
  by_cases a : l ≤ key t ∧ key t < r
  · simp only [paid,a] at e ⊢
    exact (outputLaw t).ok _ _ (V.read_add _) (pay_ok (succeed first_correct) b i) e
  · simp only [paid,a,ite_false] at e ⊢
    cases e
    simp

theorem join {l m r : ℕ} (hl : l ≤ m) (hr : m ≤ r) {v w : V}
    (x : Charged l m v) (y : Charged m r w) : Charged l r (v.add w) := by
  intro b i
  have e (t : Token) : paid b i l m t + paid b i m r t = paid b i l r t := by
    unfold paid
    split_ifs <;> first | omega | simp
  rw [V.read_add,x b i,y b i,← mul_add,← Dist.add,funext e]

theorem complete {v : V} (h : Charged 0 36 v) (b i : Bool) :
    V.val (.rate b i) v = seed * law31.eval (toll b i) := by
  have e (t : Token) : paid b i 0 36 t = (output t).eval (toll b i) := by
    have k : key t < 36 := by cases t <;> simp [key]
    simp [paid,k]
  rw [h b i,funext e]
  rfl

end
end HeapBounds.Truncation.Concrete.Stake
