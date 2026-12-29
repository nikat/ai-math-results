import HeapBounds.FrequencyCertificate

/-! Linear evaluation after tabulating score tails. The untouched
member of a residual pair enters only through eleven thresholds. -/
namespace HeapBounds.Truncation.Concrete.Count
open Boundary
noncomputable section
set_option maxRecDepth 9000
set_option maxHeartbeats 700000

def cutoff (k : ℕ) (y : thirtyOne.S) :=
  !right31 y && decide (9 < k + score31 y)

def massTail (k : ℕ) := unpack (fun y => ind (cutoff k y))

def scoreTail (b : Bool) (i k : ℕ) :=
  unpack (fun y => if cutoff k y then side b i y else nat 0)

/-- Select a closed term per threshold so repeated visits to the same
score can reuse the same exact tail sum during reduction. -/
def tab (f : ℕ → Part) : ℕ → Part
  | 0 => f 0
  | 1 => f 1
  | 2 => f 2
  | 3 => f 3
  | 4 => f 4
  | 5 => f 5
  | 6 => f 6
  | 7 => f 7
  | 8 => f 8
  | 9 => f 9
  | _ => f 10

theorem tab_eq (f : ℕ → Part) (k : ℕ) : tab f (min 10 k) = f (min 10 k) := by
  have h : min 10 k ≤ 10 := min_le_left _ _
  generalize min 10 k = j at *
  rcases j with _|(_|(_|(_|(_|(_|(_|(_|(_|(_|(_|(j))))))))))) <;> first | rfl | omega

def residualFee (b : Bool) (i : ℕ) : thirtyOne.S ⊕ thirtyOne.Pending → Part
  | .inr _ => nat 0
  | .inl x =>
    let k := min 10 (score31 x)
    if right31 x then nat 0 else
      mul (ratio 1 2 (by decide)) (add (mul (side b i x) (tab massTail k)) (tab (scoreTail b i) k))

theorem cut (x y : thirtyOne.S) :
    scoreV (thirtyOne.unknown x y) =
      (!right31 x && cutoff (min 10 (score31 x)) y) := by
  have h : (9 < score31 x + score31 y) ↔ (9 < min 10 (score31 x) + score31 y) := by omega
  cases hx : right31 x <;> cases hy : right31 y <;>
    simp [scoreV,score63,unreserved,Level.unknown,cutoff,hx,hy,h]

theorem compact (b : Bool) (i : ℕ) (x : thirtyOne.S) :
    (residualFee b i (.inl x)).val = residual.eval (returned b i (.inl x)) := by
  cases hx : right31 x with
  | true =>
    have h (y : thirtyOne.S) : returned b i (.inl x) y = 0 := by
      change Dist.indicator scoreV (thirtyOne.unknown x y) * _ = 0
      simp [Dist.indicator,cut,hx]
    simp only [residualFee,hx,ite_true,nat_val,Nat.cast_zero,funext h,Dist.const]
  | false =>
    let k := min 10 (score31 x)
    let a := fun y => (ind (cutoff k y)).val
    let d := fun y => (if cutoff k y then side b i y else nat 0).val
    have h (y : thirtyOne.S) :
        returned b i (.inl x) y = 1/2 * ((side b i x).val * a y + d y) := by
      change Dist.indicator scoreV (thirtyOne.unknown x y) * avg b i x y = _
      unfold Dist.indicator
      rw [cut,hx]
      cases hy : cutoff k y <;> simp [a,d,ind,avg,score,k] at hy ⊢
      all_goals simp [hy]
      ring
    rw [funext h,Dist.mul,Dist.add,Dist.mul]
    simp only [residualFee,hx,Bool.false_eq_true,ite_false,mul_val,add_val,ratio_val,
      tab_eq,massTail,scoreTail,unpack_val]
    push_cast
    rfl

theorem residualFee_val (b : Bool) (i : ℕ) (z : thirtyOne.S ⊕ thirtyOne.Pending) :
    (residualFee b i z).val = residual.eval (returned b i z) := by
  cases z with
  | inl x => exact compact b i x
  | inr x =>
    change (nat 0).val = residual.eval (fun _ => 0*(0:ℝ))
    simp [Dist.const]

def compressed (b : Bool) (i : ℕ) (x : thirtyOne.S) :=
  if right31 x then (level31.low true x).run (fun z => fee b i z anchor)
  else mul (share x) ((level31.low true x).run (residualFee b i))

theorem compressed_val (b : Bool) (i : ℕ) (x : thirtyOne.S) :
    (compressed b i x).val = (portion b i x).val := by
  have h (z : thirtyOne.S ⊕ thirtyOne.Pending) :
      (residualFee b i z).val = (unpack (fee b i z)).val :=
    (residualFee_val b i z).trans (ordinary_val b i z).symm
  unfold compressed portion
  split
  · rfl
  · rw [mul_val,mul_val,Exact.ok,Exact.ok,funext h]

def folded (b : Bool) (i : ℕ) := mul (ratio 62 63 (by decide)) (all31.run (compressed b i))

theorem folded_val (b : Bool) (i : ℕ) : (folded b i).val = law63.eval (event b i) := by
  refine Eq.trans ?_ (result_val b i)
  rw [folded,result,mul_val,mul_val,Exact.ok,Exact.ok,funext (compressed_val b i)]

open TermCheck.PrefixData

def tests :=
  check (folded false 0) 4948879257710299 6950501947265625 &&
  check (folded false 1) 2141982283703 11120803115625 &&
  check (folded true 0) 135655896545568499 333624093468750000 &&
  check (folded true 1) 100268871614816837 333624093468750000

theorem match_test {b : Bool} {i a d : ℕ} (h : check (folded b i) a d = true) (hd : 0 < d) :
    check (result b i) a d = true := by
  have e := (result_val b i).trans ((folded_val b i).symm.trans (checked h hd))
  let x := result b i
  change (x.num:ℝ)/x.den = (a:ℝ)/d at e
  rw [div_eq_div_iff (by exact_mod_cast x.pos.ne') (by exact_mod_cast hd.ne'),
    mul_comm (a:ℝ)] at e
  exact decide_eq_true (show x.num*d = x.den*a by exact_mod_cast e)

theorem from_tests (h : tests = true) : VisitClasses := by
  simp only [tests,Bool.and_eq_true] at h
  apply classes
  simp only [frequencies,Bool.and_eq_true]
  exact ⟨⟨⟨match_test h.1.1.1 (by decide),match_test h.1.1.2 (by decide)⟩,
    match_test h.1.2 (by decide)⟩,match_test h.2 (by decide)⟩

end
end HeapBounds.Truncation.Concrete.Count
#print axioms HeapBounds.Truncation.Concrete.Count.folded_val

#print axioms HeapBounds.Truncation.Concrete.Count.from_tests
