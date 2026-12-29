import HeapBounds.StakeTail

namespace HeapBounds.Truncation.Concrete.Stake
open Boundary
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def anchorV : V := ⟨D,0,0,D,0⟩

theorem anchor_ok (q : Slot) :
    V.val q anchorV = D * payoff q Count.anchor := by
  have h : batch Count.anchor 8 = some ⟨8,0,0,8,0⟩ := by
    rfl
  have e := batch_ok h q
  rcases q with _ | ⟨_|_,_|_⟩ <;>
    norm_num [V.val,V.read,anchorV] at e ⊢ <;> simp [e]

def mate (t : Table) (s : Bool) (x : thirtyOne.S) : V :=
  if s then anchorV else V.scale 315 (t.get (min 10 (score31 x)))

def pool (s : Bool) : Dist thirtyOne.S := if s then Dist.point Count.anchor else residual

def sent (x : thirtyOne.S) (q : Slot) (y : thirtyOne.S) :=
  Dist.indicator scoreV (thirtyOne.unknown x y) * payoff q y

theorem mate_ok {t : Table} (h : Correct t) (s : Bool) (q : Slot)
    {x : thirtyOne.S} (hx : right31 x = false) :
    V.val q (mate t s x) = D * (pool s).eval (sent x q) := by
  have e (y : thirtyOne.S) : sent x q y = filter q (min 10 (score31 x)) y := by
    simp [sent,Dist.indicator,Count.cut,hx,filter]
  rw [funext e]
  cases s
  · change V.val q (V.scale 315 _) = D * residual.eval _
    rw [V.read_scale,← h q _ (min_le_left _ _),Table.val]
    push_cast
    ring
  · change V.val q anchorV = D * filter q (min 10 (score31 x)) Count.anchor
    have c : Count.cutoff (min 10 (score31 x)) Count.anchor = true := by
      have a : score31 Count.anchor = 10 := by rfl
      have b : right31 Count.anchor = false := by rfl
      simp [Count.cutoff,a,b]
    rw [filter,ite_eq_left c,anchor_ok]

def joint (t : Table) (s : Bool) (z : thirtyOne.S ⊕ thirtyOne.Pending) (n : ℕ) : Option V :=
  match z with
  | .inr _ => some V.zero
  | .inl x => if right31 x then some V.zero else
    (batch x n).map fun v => V.fuse v (mate t s x)

theorem joint_ok {t : Table} (ht : Correct t) (s b i : Bool)
    (z : thirtyOne.S ⊕ thirtyOne.Pending) (n : ℕ) (v : V) (h : joint t s z n = some v) :
    V.val (.rate b i) v = n * (2 * D * (pool s).eval (Count.returned b i.toNat z)) := by
  cases z with
  | inr _ =>
    cases h
    change V.val _ V.zero = _ * (_ * (pool s).eval fun _ => 0*(0:ℝ))
    simp [Dist.const]
  | inl x =>
    cases hx : right31 x with
    | true =>
      simp [joint,hx] at h
      subst v
      have e (y : thirtyOne.S) : Count.returned b i.toNat (.inl x) y = 0 := by
        change Dist.indicator scoreV (thirtyOne.unknown x y) * _ = 0
        simp [Dist.indicator,Count.cut,hx]
      simp [funext e,Dist.const]
    | false =>
      simp [joint,hx] at h
      obtain ⟨u,hu,rfl⟩ := h
      rw [V.read_fuse,batch_ok hu,batch_ok hu,mate_ok ht s _ hx,mate_ok ht s _ hx]
      have e : 2 * (pool s).eval (Count.returned b i.toNat (.inl x)) =
          (pool s).eval (sent x (.rate b i)) +
          payoff (.rate b i) x * (pool s).eval (sent x .mass) := by
        rw [← Dist.mul,← Dist.mul,← Dist.add]
        apply congrArg (pool s).eval
        funext y
        change 2 * (Dist.indicator scoreV (thirtyOne.unknown x y) *
          ((Count.score b i.toNat x + Count.score b i.toNat y)/2)) = _
        simp only [sent,payoff]
        ring
      change (n:ℝ)*1*_+_ = _
      rw [mul_comm (2:ℝ) (D:ℝ),mul_assoc (D:ℝ) 2,e]
      ring

end
end HeapBounds.Truncation.Concrete.Stake
