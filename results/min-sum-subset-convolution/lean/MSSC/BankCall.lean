import MSSC.BankWrap

/-! A single tensor call recovers its output pointer and restores
the complete request state before the collection loop. -/
namespace MSSC.RAM.Flow.BankK
open Covering Covering.Bundle Kron FuseK RingK FoldK DonorK

variable {n a b c w m K J u A B L E H W M v x y₁ y₂ j e : Nat}
    {T : Tensor3 a b c} {plan : Plan a b c K} {a₀ : Fin a} {b₀ : Fin b} {c₀ : Fin c}
    {st : Mem}


variable (V : Nat) (xs : List (Raw a m w (m/K+1))) (ys : List (Raw b m w (m/K+1)))

def Answers (plan : Plan a b c K) (hK : 0 < K) (c₀ : Fin c) (pos : 0 < V)
    (x u A B : Nat) (T : Tensor3 a b c) (t : Mem) :=
  ∀ (z : Word c m) (o : Word (2^w) (m/K+1)), suffixWeight o = A+B →
    ∀ target : Int, t (answerAddr plan x u hK c₀ pos z o target) = rawSum V T xs ys z o target

def call (plan : Plan a b c K) (w u : Nat) :=
  wrap (combined w (factors plan)) u (HistK.command u (combined w (factors plan)))

def price (plan : Plan a b c K) (w u j J L β m E D : Nat) :=
  (L+β+2)^degree (a^K) (b^K) (c^K) plan.length w j u *
    (2^(E+L/u) * (J^K*J^m * 2^(w*(m/K+1)))) + 18*D +
    sizeCost (boundK L β j u) (m/K+1) + 42

theorem call_eval {β : Nat} (hK : 0 < K) (one : T a₀ b₀ c₀ = 1) (ok : Tensor.Represents T plan)
    (hx : ∀ e ∈ xs, suffixWeight e.2.1 = A) (hy : ∀ e ∈ ys, suffixWeight e.2.1 = B)
    (unit : st 3 = 1) (fit : Fit W st)
    (base : st 49 = x) (power : st 29 = ↑(m/K+1 : Nat)) (len : st 46 = V)
    (start : 87 ≤ x) (last : Addr H W (origin x u V+8*needed plan w m V))
    (budget : 0 < J) (hp : a ≤ J) (hq : b ≤ J) (hs : c ≤ J) (fits : plan.length ≤ J^K)
    (pos : 0 < V) (digit : 0 < u)
    (left : HistK.Source st H W y₁ 4 5 M v ((xs.map (bundle hK a₀)).map FuseK.encode))
    (right : HistK.Source st H W y₂ 6 7 M v ((ys.map (bundle hK b₀)).map FuseK.encode))
    (sx : y₁+3*xs.length ≤ x-7 ∨ origin x u V+8*needed plan w m V ≤ y₁)
    (sy : y₂+3*ys.length ≤ x-7 ∨ origin x u V+8*needed plan w m V ≤ y₂)
    (size : m < L) (he : E ≤ L) (limit : V ≤ (L+β+2)^j * 2^E)
    (input : M+v ≤ (L+β+2)^e)
    (bits : (L+β+2)^groupWidthDegree (combined w (factors plan)).widthConstant j u e ≤ W) :
    ∃ t steps,
      steps + 8*(needed plan w m V + block u V) ≤
        price plan w u j J L β m E (xs.length+ys.length) ∧
      Eval H W (call plan w u) st t steps ∧ Answers V xs ys plan hK c₀ pos x u A B T t ∧
      t 2 = 0 ∧ t 3 = 1 ∧ t 29 = ↑(CollectK.bank plan x u V w m) ∧
      Outside x (origin x u V+8*needed plan w m V) st t := by
  let F := combined w (factors plan)
  have vol : span (a^K*2^w) (b^K*2^w) (c^K*2^w) (plan.length*2^w) (m/K+1) V =
      needed plan w m V := by rw [span,volume_pair,needed,capacity]
  have rank := Nat.mul_pos (fits_positive one ok) (Nat.two_pow_pos w)
  obtain ⟨dim,range⟩ := FoldK.bounds (u:=u) he limit
  have small := Nat.le_trans (round_lengths hK m).1 size
  have init := size_bits F small he limit pos input bits
  unfold CollectK.bank price
  rw [←vol]
  apply wrap_eval F unit fit power base len start (by rwa [vol]) pos digit rank range dim init
  intro a' keep
  have fixed (j : Nat) (hj : j ≤ 49) (ne : j ≠ 11) := keep j ne (.inl (by omega))
  have bound : x ≤ origin x u V := Nat.le_add_right ..
  have ls := left.change (t:=a') (by decide) (by decide) (by
    intro j hj
    have low := left.2.2.1
    simp only [List.length_map] at hj
    exact keep j (by omega) (by omega))
  have rs := right.change (t:=a') (by decide) (by decide) (by
    intro j hj
    have low := right.2.2.1
    simp only [List.length_map] at hj
    exact keep j (by omega) (by omega))
  obtain ⟨t,d,ev,out,_,_,frame,cost⟩ := FuseK.plan_eval hK one ok hx hy
    ((fixed 49 (by decide) (by decide)).trans base)
    ((fixed 29 (by decide) (by decide)).trans power)
    ((fixed 46 (by decide) (by decide)).trans len) (by omega)
    last budget hp hq hs fits pos digit ls rs (by omega) (by omega) size he limit input bits
  rw [vol]
  refine ⟨t,d,cost,ev,frame,?_⟩
  intro s same z o ho target
  have orig := out z o ho target
  have lo := (answerAddr_bounds plan x u hK c₀ pos z o target).1
  exact (same _ (by omega)).trans orig

end MSSC.RAM.Flow.BankK
