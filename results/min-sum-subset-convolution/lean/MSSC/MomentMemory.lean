import MSSC.MomentWeight

/-! Run the same histogram/tensor program on the existing streams.
The two flags select the signed values or unit weights on each side.
Every represented label is available in the usual answer interval. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Bundle Kron FuseK RingK FoldK DonorK

variable {n a b c w m K J u A B L E H W M v x y₁ y₂ j e : Nat}
    {T : Tensor3 a b c} {plan : Plan a b c K} {a₀ : Fin a} {b₀ : Fin b} {c₀ : Fin c}
    {st : Mem} {D : MapSpec n}

def weight (mode : Bool) (X : Table n) : Table n := fun i => factor mode (X i)

def left (P : Inputs D a b w (m/K+1) m) (hK : 0 < K) (a₀ : Fin a) (X : Table n) (mode : Bool) :=
  ((P.xs.map (rawLeft P X (weight mode X))).map (bundle hK a₀)).map FuseK.encode

def right (P : Inputs D a b w (m/K+1) m) (hK : 0 < K) (b₀ : Fin b) (Y : Table n) (mode : Bool) :=
  ((P.ys.map (rawRight P Y (weight mode Y))).map (bundle hK b₀)).map FuseK.encode

theorem left_set (P : Inputs D a b w (m/K+1) m) (hK : 0 < K) (a₀ : Fin a) (X : Table n)
    (before after : Bool) :
    (left P hK a₀ X before).map (setWeight after) = left P hK a₀ X after := by
  simp only [left,List.map_map]
  rfl

theorem right_set (P : Inputs D a b w (m/K+1) m) (hK : 0 < K) (b₀ : Fin b) (Y : Table n)
    (before after : Bool) :
    (right P hK b₀ Y before).map (setWeight after) = right P hK b₀ Y after := by
  simp only [right,List.map_map]
  rfl

theorem left_unit (P : Inputs D a b w (m/K+1) m) (hK : 0 < K) (a₀ : Fin a) (X : Table n) :
    left P hK a₀ X false = P.leftStream hK a₀ X := rfl

theorem right_unit (P : Inputs D a b w (m/K+1) m) (hK : 0 < K) (b₀ : Fin b) (Y : Table n) :
    right P hK b₀ Y false = P.rightStream hK b₀ Y := rfl

def channel (wx wy : Bool) (u w : Nat) (plan : Plan a b c K) :=
  Cmd.seq (reweight wx 4 5) (.seq (reweight wy 6 7) (HistK.command u (combined w (factors plan))))

variable (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
    (P : Inputs (p.stage i).D a b w (m/K+1) m)

local notation "X₀" => AxisK.X β k f g h p.plan.r
local notation "Y₀" => AxisK.Y β k f g h p.plan.r
local notation "Z₀" => AxisK.Z β k f g h p.plan.r

theorem channel_eval (wx wy : Bool) {lx ry : Bool}
    (hK : 0 < K) (one : T a₀ b₀ c₀ = 1) (ok : Tensor.Represents T plan)
    (hx : ∀ e ∈ P.xs, suffixWeight (P.U e) = A) (hy : ∀ e ∈ P.ys, suffixWeight (P.W e) = B)
    (base : st 49 = x) (power : st 29 = ↑(m/K+1 : Nat)) (len : st 46 = V)
    (start : 80 ≤ x) (last : Addr H W (origin x u V+8*needed plan w m V))
    (budget : 0 < J) (hp : a ≤ J) (hq : b ≤ J) (hs : c ≤ J) (fits : plan.length ≤ J^K)
    (pos : 0 < V) (digit : 0 < u)
    (srcX : HistK.Source st H W y₁ 4 5 M v (left P hK a₀ X₀ lx))
    (srcY : HistK.Source st H W y₂ 6 7 M v (right P hK b₀ Y₀ ry))
    (sep : y₁+3*P.xs.length ≤ y₂ ∨ y₂+3*P.ys.length ≤ y₁)
    (sx : y₁+3*P.xs.length ≤ x ∨ origin x u V+8*needed plan w m V ≤ y₁)
    (sy : y₂+3*P.ys.length ≤ x ∨ origin x u V+8*needed plan w m V ≤ y₂)
    (size : m < L) (he : E ≤ L) (limit : V ≤ (L+β+2)^j * 2^E)
    (input : M+v ≤ (L+β+2)^e) (width : v+2 ≤ W)
    (bits : (L+β+2)^groupWidthDegree (combined w (factors plan)).widthConstant j u e ≤ W) :
    ∃ t steps, Eval H W (channel wx wy u w plan) st t steps ∧
      (∀ l ∈ p.plan.cellKeys p.field, ∀ (γ : Mask.Addr (p.stage i).D.bits)
        (z : Word c m) (o : Word (2^w) (m/K+1)), suffixWeight o = A+B →
        Realizes p i l γ P T z o →
        t (answerAddr plan x u hK c₀ pos z o (Z₀ l.1)) =
          dense (product (weight wx X₀) (weight wy Y₀)) l p β k f g h i V) ∧
      HistK.Source t H W y₁ 4 5 M v (left P hK a₀ X₀ wx) ∧
      HistK.Source t H W y₂ 6 7 M v (right P hK b₀ Y₀ wy) ∧
      (∀ j, sizeSafe j → j < x ∨ origin x u V+8*needed plan w m V ≤ j →
        j < y₁ ∨ y₁+3*P.xs.length ≤ j → j < y₂ ∨ y₂+3*P.ys.length ≤ j → t j = st j) ∧
      steps + 8*(needed plan w m V + block u V) ≤
        (L+β+2)^degree (a^K) (b^K) (c^K) plan.length w j u *
          (2^(E+L/u) * (J^K*J^m * 2^(w*(m/K+1)))) + 26*(P.xs.length+P.ys.length)+10 := by
  have lo := srcX.2.2.1
  have hi := srcY.2.2.1
  obtain ⟨s,ev₁,X₁,keep₁⟩ := reweight_eval wx (by decide) (by decide) srcX width
  rw [left_set] at X₁
  simp only [left,List.length_map] at ev₁ keep₁
  have Y₁ : HistK.Source s H W y₂ 6 7 M v (right P hK b₀ Y₀ ry) := by
    apply srcY.change (by decide) (by decide)
    intro j hj
    simp only [right,List.length_map] at hj
    exact keep₁ j (by unfold sizeSafe; omega) (by omega)
  obtain ⟨s',ev₂,Y₂,keep₂⟩ := reweight_eval wy (by decide) (by decide) Y₁ width
  rw [right_set] at Y₂
  simp only [right,List.length_map] at ev₂ keep₂
  have X₂ : HistK.Source s' H W y₁ 4 5 M v (left P hK a₀ X₀ wx) := by
    apply X₁.change (by decide) (by decide)
    intro j hj
    simp only [left,List.length_map] at hj
    exact keep₂ j (by unfold sizeSafe; omega) (by omega)
  have reg (j : Nat) (hj : j = 49 ∨ j = 29 ∨ j = 46) : s' j = st j :=
    (keep₂ j (by unfold sizeSafe; omega) (by omega)).trans
      (keep₁ j (by unfold sizeSafe; omega) (by omega))
  have left_eq : ∀ r ∈ P.xs.map (rawLeft P X₀ (weight wx X₀)), suffixWeight r.2.1 = A := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact hx e he
  have right_eq : ∀ r ∈ P.ys.map (rawRight P Y₀ (weight wy Y₀)), suffixWeight r.2.1 = B := by
    intro r hr
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact hy e he
  obtain ⟨t,steps,ev,out,X₃,Y₃,frame,cost⟩ :=
    plan_eval hK one ok left_eq right_eq ((reg _ (by decide)).trans base)
      ((reg _ (by decide)).trans power) ((reg _ (by decide)).trans len)
      start last budget hp hq hs fits pos digit X₂ Y₂ (by rwa [List.length_map]) (by rwa [List.length_map])
      size he limit input bits
  rw [List.length_map,List.length_map] at cost
  refine ⟨t,_,ev₁.seq (ev₂.seq ev),?_,X₃,Y₃,?_,by omega⟩
  · intro l hl γ z o ho realized
    exact (out z o ho (Z₀ l.1)).trans (weighted_eq p β k f g h i V l γ P T z o _ _ hl realized)
  · intro j hj off dx dy
    exact (frame j hj off).trans ((keep₂ j (.inl hj) dy).trans (keep₁ j (.inl hj) dx))

end MSSC.RAM.Flow.MomentK
