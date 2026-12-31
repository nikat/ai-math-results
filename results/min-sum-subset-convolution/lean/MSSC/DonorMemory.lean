import MSSC.DonorEval
import MSSC.DonorTensor

/-! One evaluation of the padded tensor plan stores the dense counts
for every label represented by the supplied streams. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Bundle Kron FuseK RingK FoldK

variable {n a b c w m K J u A B L E H W M v x y₁ y₂ j e : Nat}
    {T : Tensor3 a b c} {plan : Plan a b c K} {a₀ : Fin a} {b₀ : Fin b} {c₀ : Fin c}
    {st : Mem} {D : MapSpec n}

def Inputs.leftStream (P : Inputs D a b w (m/K+1) m) (hK : 0 < K) (a₀ : Fin a)
    (X : Table n) :=
  ((P.xs.map (P.X X)).map (bundle hK a₀)).map FuseK.encode

def Inputs.rightStream (P : Inputs D a b w (m/K+1) m) (hK : 0 < K) (b₀ : Fin b)
    (Y : Table n) :=
  ((P.ys.map (P.Y Y)).map (bundle hK b₀)).map FuseK.encode

def answerAddr {V : Nat} (plan : Plan a b c K) (x u : Nat) (hK : 0 < K)
    (c₀ : Fin c) (pos : 0 < V) (z : Word c m) (o : Word (2^w) (m/K+1)) (target : Int) :=
  origin x u V + 2*needed plan w m V +
    ((index (paired (packWord hK c₀ z) o)).val*V + (Cyclic.key pos target).val)

theorem answerAddr_bounds {V : Nat} (plan : Plan a b c K) (x u : Nat) (hK : 0 < K)
    (c₀ : Fin c) (pos : 0 < V) (z : Word c m) (o : Word (2^w) (m/K+1)) (target : Int) :
    origin x u V + 2*needed plan w m V ≤ answerAddr plan x u hK c₀ pos z o target ∧
    answerAddr plan x u hK c₀ pos z o target < origin x u V + 3*needed plan w m V := by
  have hi : (index (paired (packWord hK c₀ z) o)).val <
      SliceK.volume (a^K*2^w) (b^K*2^w) (c^K*2^w) (plan.length*2^w) (m/K+1) :=
    Nat.lt_of_lt_of_le (Fin.isLt _) (Nat.pow_le_pow_left (by omega) _)
  rw [volume_pair] at hi
  have slots := Nat.mul_le_mul_right V hi
  rw [Nat.succ_mul,Nat.mul_comm (SliceK.volume .. * _) V] at slots
  have := (Cyclic.key pos target).isLt
  unfold answerAddr needed capacity
  omega

variable (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
    (P : Inputs (p.stage i).D a b w (m/K+1) m)

theorem memory_eval (hK : 0 < K) (one : T a₀ b₀ c₀ = 1) (ok : Tensor.Represents T plan)
    (hx : ∀ e ∈ P.xs, suffixWeight (P.U e) = A) (hy : ∀ e ∈ P.ys, suffixWeight (P.W e) = B)
    (base : st 49 = x) (power : st 29 = ↑(m/K+1 : Nat)) (len : st 46 = V)
    (start : 80 ≤ x) (last : Addr H W (origin x u V+8*needed plan w m V))
    (budget : 0 < J) (hp : a ≤ J) (hq : b ≤ J) (hs : c ≤ J) (fits : plan.length ≤ J^K)
    (pos : 0 < V) (digit : 0 < u)
    (left : HistK.Source st H W y₁ 4 5 M v (P.leftStream hK a₀ (AxisK.X β k f g h p.plan.r)))
    (right : HistK.Source st H W y₂ 6 7 M v (P.rightStream hK b₀ (AxisK.Y β k f g h p.plan.r)))
    (sx : y₁+3*P.xs.length ≤ x ∨ origin x u V+8*needed plan w m V ≤ y₁)
    (sy : y₂+3*P.ys.length ≤ x ∨ origin x u V+8*needed plan w m V ≤ y₂)
    (size : m < L) (he : E ≤ L) (limit : V ≤ (L+β+2)^j * 2^E)
    (input : M+v ≤ (L+β+2)^e)
    (bits : (L+β+2)^groupWidthDegree (combined w (factors plan)).widthConstant j u e ≤ W) :
    ∃ t steps, Eval H W (HistK.command u (combined w (factors plan))) st t steps ∧
      (∀ l ∈ p.plan.cellKeys p.field, ∀ (γ : Mask.Addr (p.stage i).D.bits)
        (z : Word c m) (o : Word (2^w) (m/K+1)), suffixWeight o = A+B →
        Realizes p i l γ P T z o →
        t (answerAddr plan x u hK c₀ pos z o (AxisK.Z β k f g h p.plan.r l.1)) =
          ↑(denseCount p β k f g h i V l)) ∧
      HistK.Source t H W y₁ 4 5 M v (P.leftStream hK a₀ (AxisK.X β k f g h p.plan.r)) ∧
      HistK.Source t H W y₂ 6 7 M v (P.rightStream hK b₀ (AxisK.Y β k f g h p.plan.r)) ∧
      (∀ j, sizeSafe j → j < x ∨ origin x u V+8*needed plan w m V ≤ j → t j = st j) ∧
      steps + 8*(needed plan w m V + block u V) ≤
        (L+β+2)^degree (a^K) (b^K) (c^K) plan.length w j u *
          (2^(E+L/u) * (J^K*J^m * 2^(w*(m/K+1)))) + 18*(P.xs.length+P.ys.length) := by
  have left_eq : ∀ r ∈ P.xs.map (P.X (AxisK.X β k f g h p.plan.r)), suffixWeight r.2.1 = A := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact hx e he
  have right_eq : ∀ r ∈ P.ys.map (P.Y (AxisK.Y β k f g h p.plan.r)), suffixWeight r.2.1 = B := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact hy e he
  obtain ⟨t,steps,ev,out,keep₁,keep₂,frame,cost⟩ :=
    plan_eval hK one ok left_eq right_eq base power len start last budget hp hq hs fits pos
      digit left right (by rwa [List.length_map]) (by rwa [List.length_map]) size he limit input bits
  rw [List.length_map,List.length_map] at cost
  refine ⟨t,steps,ev,?_,keep₁,keep₂,frame,cost⟩
  intro l hl γ z o ho realized
  exact (out z o ho (AxisK.Z β k f g h p.plan.r l.1)).trans
    (DonorK.query_eq p β k f g h i V l γ P T z o hl realized)

end MSSC.RAM.Flow.DonorK
