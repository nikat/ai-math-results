import MSSC.FloorFilterChoice
import MSSC.FlowStep

/-! Six RAM instructions compute the signed floor coordinate. Just two
registers change. A single explicit bound covers the Euclidean quotient
and product even for a negative input. -/

namespace MSSC.FloorFilter
open MSSC.RAM.Flow MSSC.Filter

variable {H W p q a U X : Nat} {x : Int}

theorem data_of_bound {i : Int} {b : Nat} (fits : Data W (b : Int))
    (small : i.natAbs ≤ b) : Data W i := by
  have cap : Addr (b+1) W b := ⟨Nat.le_refl _, fits⟩
  exact (cap.down small).width

theorem digit_range (hp : 0 < p) (hq : 0 < q) (a x : Int) :
    0 ≤ digit p q a x ∧ digit p q a x < p := by
  have qpos : 0 < (q : Int) := by omega
  have ppos : 0 < (p : Int) := by omega
  have nz := Int.ne_of_gt qpos
  unfold digit
  exact ⟨Int.ediv_nonneg (Int.mul_nonneg (by omega) (Int.emod_nonneg _ nz)) (by omega),
    (Int.ediv_lt_iff_lt_mul qpos).mpr (Int.mul_lt_mul_of_pos_left
      (Int.emod_lt_of_pos _ qpos) ppos)⟩

def capacity (U X : Nat) := U*(X+U+1)

/-- x is an arbitrary signed table entry. The radix and both coordinates
of a trial are at most U. -/
theorem fits_digit (hp : 0 < p) (hq : 0 < q) (pU : p ≤ U) (qU : q ≤ U)
    (aU : a ≤ U) (xX : x.natAbs ≤ X) (cap : Data W (capacity U X : Int)) :
    let y := (a : Int)*x
    let r := y % q
    Data W y ∧ Data W (y/q) ∧ Data W ((q : Int)*(y/q)) ∧ Data W r ∧
    Data W ((p : Int)*r) ∧ Data W (digit p q a x) := by
  let y := (a : Int)*x
  have qpos : 0 < (q : Int) := by omega
  have low := Int.emod_nonneg y (Int.ne_of_gt qpos)
  have hi := Int.emod_lt_of_pos y qpos
  have ey : y.natAbs ≤ U*X := by
    rw [show y = _ from rfl,Int.natAbs_mul]
    exact Nat.mul_le_mul aU xX
  have rem := Int.mul_ediv_add_emod y (q : Int)
  have floor : ((q : Int)*(y/q)).natAbs ≤ U*X+U := by omega
  have quot : (y/q).natAbs ≤ U*X+U := by
    rw [Int.natAbs_mul] at floor
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ hq) floor
  have scaled : ((p : Int)*(y%q)).natAbs ≤ U*U := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul pU (by omega)
  have range := digit_range hp hq a x
  have cost : capacity U X = U*X+U*U+U := by simp [capacity,Nat.mul_add]
  change Data W y ∧ Data W (y/q) ∧ Data W ((q : Int)*(y/q)) ∧ Data W (y%q) ∧
    Data W ((p : Int)*(y%q)) ∧ Data W (digit p q a x)
  exact ⟨data_of_bound cap (by omega),data_of_bound cap (by omega),
    data_of_bound cap (by omega),data_of_bound cap (by omega),
    data_of_bound cap (by omega),data_of_bound cap (by omega)⟩

/-- All register numbers are literals. Use r and r+1 as scratch space. -/
def digitCmd (i j k t r : Nat) : Cmd :=
  .seq (.op (.mul r k t))
  (.seq (.op (.div (r+1) r j))
  (.seq (.op (.mul (r+1) j (r+1)))
  (.seq (.op (.sub r r (r+1)))
  (.seq (.op (.mul r i r))
        (.op (.div r r j))))))

theorem digit_eval {i j k t r : Nat} {s : Mem}
    (hp : 0 < p) (hq : 0 < q) (pU : p ≤ U) (qU : q ≤ U) (aU : a ≤ U)
    (xX : x.natAbs ≤ X) (cap : Data W (capacity U X : Int))
    (endreg : Addr H W (r+1)) (bi : i < r) (bj : j < r) (bk : k < r) (bt : t < r)
    (pi : s i = p) (qj : s j = q) (ak : s k = a) (xt : s t = x) :
    ∃ m, Eval H W (digitCmd i j k t r) s m 6 ∧ m r = digit p q a x ∧
      0 ≤ m r ∧ m r < p ∧ (∀ b, b ≠ r → b ≠ r+1 → m b = s b) := by
  obtain ⟨u,v,w,d,e,f⟩ := fits_digit hp hq pU qU aU xX cap
  have rr : Addr H W r := endreg.down (by omega)
  have ri : Addr H W i := rr.down (by omega)
  have rj : Addr H W j := rr.down (by omega)
  have rk : Addr H W k := rr.down (by omega)
  have rt : Addr H W t := rr.down (by omega)
  let y := (a : Int)*x
  let s₁ := write s r y
  let s₂ := write s₁ (r+1) (y/q)
  let s₃ := write s₂ (r+1) ((q : Int)*(y/q))
  let s₄ := write s₃ r (y%q)
  let s₅ := write s₄ r ((p : Int)*(y%q))
  have e₁ := Eval.binary .mul (m:=s) rr rk rt u (by simp [Bin.apply,ak,xt])
  have e₂ := Eval.binary .div (m:=s₁) endreg rr rj v (by
    simp [Bin.apply,s₁,write,y,qj,show j ≠ r by omega])
  have e₃ := Eval.binary .mul (m:=s₂) endreg rj endreg w (by
    simp [Bin.apply,s₂,s₁,write,y,qj,show j ≠ r by omega,show j ≠ r+1 by omega])
  have e₄ := Eval.binary .sub (m:=s₃) rr rr endreg d (by
    simp [Bin.apply,s₃,s₂,s₁,write,y,Int.emod_def])
  have e₅ := Eval.binary .mul (m:=s₄) rr ri rr e (by
    simp [Bin.apply,s₄,s₃,s₂,s₁,write,y,pi,show i ≠ r by omega,show i ≠ r+1 by omega])
  have e₆ := Eval.binary .div (m:=s₅) rr rr rj f (by
    simp [Bin.apply,s₅,s₄,s₃,s₂,s₁,write,y,digit,qj,show j ≠ r by omega,show j ≠ r+1 by omega])
  obtain ⟨lo,hi⟩ := digit_range hp hq a x
  refine ⟨_,e₁.seq (e₂.seq (e₃.seq (e₄.seq (e₅.seq e₆)))),write_same ..,
    by rw [write_same]; exact lo,by rw [write_same]; exact hi,?_⟩
  intro b h h'
  simp [s₅,s₄,s₃,s₂,s₁,write,h,h']

end MSSC.FloorFilter
