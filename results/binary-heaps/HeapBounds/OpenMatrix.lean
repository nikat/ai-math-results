import HeapBounds.OpenChild

namespace HeapBounds.Truncation.Concrete.Count.Adaptive.Open
open Boundary
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
set_option Elab.async false

/-! Four open prices in one pass. The short pass treats a word
ending at the low call. The long pass includes one or two trailing
high calls. Additional initial and final high calls are affine. -/
open Stake (Slot V)

def tariff (more : Bool) : Slot → Pay
  | .mass => one
  | .rate b i =>
    if more then W b.toNat (i.toNat+1) else if b then fun _ => 0 else W i.toNat 0

def priced (more b i : Bool) (x : thirtyOne.Known) :
    Value (tariff more (.rate b i) x) :=
  match more,b with
  | true,b => wValue b.toNat (i.toNat+1) x
  | false,false => wValue i.toNat 0 x
  | false,true => Value.zero

variable (more : Bool)

def pay (x : thirtyOne.Known) (n : ℕ) : Option V :=
  match divide n (priced more false false x).part, divide n (priced more false true x).part,
      divide n (priced more true false x).part, divide n (priced more true true x).part with
  | some a, some b, some c, some d => some ⟨n,a,b,c,d⟩
  | _,_,_,_ => none

theorem paid (q : Slot) {x : thirtyOne.Known} {n : ℕ} {v : V} (h : pay more x n = some v) :
    V.val q v = n * tariff more q x := by
  unfold pay at h
  split at h
  · rename_i a b c d ha hb hc hd
    cases h
    rcases q with _ | ⟨_|_,_|_⟩
    · simp [V.val,V.read,tariff,one]
    · exact divide_ok (v:=priced more false false x) ha
    · exact divide_ok (v:=priced more false true x) hb
    · exact divide_ok (v:=priced more true false x) hc
    · exact divide_ok (v:=priced more true true x) hd
  · contradiction

def awardWinner (x : thirtyOne.S) (n : ℕ) :=
  (select x).run V.add (fun z m => match z with
  | some y => pay more y m
  | none => some V.zero) n

def awardLoser (x : thirtyOne.S) (n : ℕ) :=
  (Stake.level31.low true x).run V.add (fun z m => match z with
  | .inl y => if right31 y then pay more (asKnown thirtyOne default31 y) m else some V.zero
  | .inr _ => some V.zero) n

theorem winner_ok (q : Slot) (x : thirtyOne.S) (n : ℕ) (v : V)
    (h : awardWinner more x n = some v) : V.val q v = n * winner (tariff more q) x := by
  refine (select x).ok _ _ (V.read_add q) ?_ h
  intro z m y e
  cases z
  · cases e
    simp [receive]
  · exact paid _ q e

theorem loser_ok (q : Slot) (x : thirtyOne.S) (n : ℕ) (v : V)
    (h : awardLoser more x n = some v) : V.val q v = n * loser (tariff more q) x := by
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
      exact paid _ q e

def play : Family → thirtyOne.S → ℕ → Option V
  | .picked | .winner => awardWinner more
  | .opened | .loser => awardLoser more

def invest (s : Family) (x : thirtyOne.S) (n : ℕ) :=
  if funds s x = 0 then some V.zero else play more s x (n*funds s x)

theorem invest_ok (s : Family) (q : Slot) (x : thirtyOne.S) (n : ℕ) (v : V)
    (h : invest more s x n = some v) :
    V.val q v = n * (funds s x * value s (tariff more q) x) := by
  unfold invest at h
  split at h
  · rename_i hz
    cases h
    simp [hz]
  rw [← mul_assoc,← Nat.cast_mul]
  cases s
  · exact winner_ok more _ _ _ _ h
  · exact loser_ok more _ _ _ _ h
  · exact winner_ok more _ _ _ _ h
  · exact loser_ok more _ _ _ _ h

def evaluate (s : Family) := Stake.all31.run V.add (invest more s) Stake.seed
def confirms (s : Family) (v : V) := Stake.check (evaluate more s) fun y => y.same v

theorem checked {s : Family} {v : V} (h : confirms more s v = true) (q : Slot) :
    V.val q v = scale s * measure s (tariff more q) := by
  obtain ⟨x,he,hx⟩ := Stake.witness (x:=evaluate more s) (p:=fun y => y.same v) h
  rw [← V.eq hx,← mean]
  exact Stake.all31.ok _ _ (V.read_add q) (invest_ok more s q) he

theorem certify {s : Family} {v : V} (h : confirms more s v = true) (q : Slot)
    (a d : ℕ) (p : 0 < d) (e : v.read q * d = scale s * a) :
    measure s (tariff more q) = (a:ℝ)/d := by
  have hs : (scale s:ℝ) ≠ 0 := by
    cases s <;> norm_num [scale,Stake.seed]
  apply mul_left_cancel₀ hs
  rw [← checked more h,mul_div_assoc',eq_div_iff (by exact_mod_cast p.ne')]
  unfold V.val
  exact_mod_cast e


end
end HeapBounds.Truncation.Concrete.Count.Adaptive.Open
