import HeapBounds.StakePair

namespace HeapBounds.Truncation.Concrete.Stake
open Boundary
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def pay (t : Table) (x : thirtyOne.S) (n : ℕ) :=
  if right31 x then (level31.low true x).run V.add (joint t true) (n*32)
  else (level31.low true x).run V.add (joint t false) (n*units x)

def toll (b i : Bool) (x : thirtyOne.S) : ℝ :=
  32 * (2 * D * (Dist.indicator right31 x * Count.givenLeft b i.toNat x +
    (Count.share x).val * Count.givenResidual b i.toNat x))

theorem pay_ok {t : Table} (ht : Correct t) (b i : Bool)
    (x : thirtyOne.S) (n : ℕ) (v : V) (h : pay t x n = some v) :
    V.val (.rate b i) v = n * toll b i x := by
  have e (s : Bool) (k : ℕ) (h : (level31.low true x).run V.add (joint t s) k = some v) :
      V.val (.rate b i) v = k * (2 * D * (thirtyOne.low true x).out.eval
        (fun z => (pool s).eval (Count.returned b i.toNat z))) := by
    rw [← Dist.mul]
    exact (level31.low true x).ok _ _ (V.read_add _) (joint_ok ht s b i) h
  cases hr : right31 x with
  | true =>
    simp [pay,hr] at h
    rw [e _ _ h,toll]
    change ((n*32:ℕ):ℝ) * (2 * D * Count.givenLeft b i.toNat x) = _
    simp [Count.share,Dist.indicator,hr,mul_assoc]
  | false =>
    simp [pay,hr] at h
    rw [e _ _ h,toll,Nat.cast_mul,units_ok]
    change _ * (2 * D * Count.givenResidual b i.toNat x) = _
    simp [Dist.indicator,hr]
    ring

def compute (t : Table) := all31.run V.add (pay t) seed

theorem result_ok {t : Table} (ht : Correct t) {v : V} (h : compute t = some v)
    (b i : Bool) : 62 * V.val (.rate b i) v =
        (63 * seed * 32 * 2 * D) * law63.eval (Count.event b i.toNat) := by
  have a := all31.ok (V.val (.rate b i)) _ (V.read_add _) (pay_ok ht b i) h
  rw [a,Count.reduce]
  unfold toll
  rw [Dist.mul,Dist.mul,Dist.add,Count.right_law,Count.residual_law]
  ring

theorem checked {t : Table} (ht : Correct t) {v : V} (h : compute t = some v)
    {b i : Bool} {a d : ℕ} (hd : 0 < d)
    (hv : 62 * v.read (.rate b i) * d = (63 * seed * 32 * 2 * D) * a) :
    Count.check (Count.folded b i.toNat) a d = true := by
  let x := Count.folded b i.toNat
  have e := result_ok ht h b i
  rw [← Count.folded_val] at e
  have p : 0 < (63 * seed * 32 * 2 * D:ℝ) := by norm_num [D,seed]
  have f : x.val = (a:ℝ)/d := by
    apply mul_left_cancel₀ p.ne'
    rw [← e,mul_div_assoc',eq_div_iff (show (d:ℝ) ≠ 0 by exact_mod_cast hd.ne')]
    unfold V.val
    exact_mod_cast hv
  change (x.num:ℝ)/x.den = (a:ℝ)/d at f
  rw [div_eq_div_iff (by exact_mod_cast x.pos.ne') (by exact_mod_cast hd.ne'),
    mul_comm (a:ℝ)] at f
  exact decide_eq_true (show x.num*d = x.den*a by exact_mod_cast f)

end
end HeapBounds.Truncation.Concrete.Stake
