import ClockSpectra.RadixGeneralRec

/-! Normalization by two endpoint translations in the same-stripe case. -/
namespace ClockSpectra.RadixGeneral
open Profile

structure Same (P : Rules) (z : Bool) (l m u v : W) : Prop extends Shape P where
  hl : 0 ∉ l
  hm : 0 ∉ m
  hu : 0 ∉ u
  hv : 0 ∉ v
  active : stripe z (P 0)=l++[0]++m++[0]++u
  passive : stripe (!z) (P 0)=v

def leftEnd (z : Bool) (l : W) := (pi*low l-digit z)*(pi+1)
def rightEnd (s : Bool) (u : W) := (pi*low u+digit s)*(pi+1)
theorem bit_left (z : Bool) (l : W) : bit (leftEnd z l) = !z := by
  cases z <;> simp [bit,leftEnd,digit] <;> omega
theorem bit_right (s : Bool) (u : W) : bit (rightEnd s u) = !s := by
  cases s <;> simp [bit,rightEnd,digit] <;> omega
theorem carry_left (z : Bool) (l : W) :
    carry true (leftEnd z l) + low l=leftEnd z l := by
  apply D.ext <;> simp only [carry,bit_left] <;> cases z <;>
    simp [leftEnd,digit] <;> omega
theorem carry_right (s : Bool) (u : W) :
    low u + carry s (rightEnd s u)=rightEnd s u := by
  apply D.ext <;> simp only [carry,bit_right] <;> cases s <;>
    simp [rightEnd,digit] <;> omega

variable {P : Rules} {z : Bool} {l m u v : W}

def U (P : Rules) (a b : D) := T a ⋆ applyW P [0] ⋆ T b

theorem U_active (f : Act) (z s : Bool) (l m u : W) :
    let a := leftEnd z l
    let b := rightEnd s u
    T (carry true a) ⋆ (T (low l) ⋆ f ⋆ T (low m) ⋆ f ⋆ T (low u)) ⋆ T (carry s b) =
    T a ⋆ f ⋆ T b ⋆ T (low m-a-b) ⋆ (T a ⋆ f ⋆ T b) := by
  intro a b
  have hf : T (carry true a) ⋆ T (low l)=T a := by rw [T_add];exact congrArg T (carry_left _ _)
  have hg : T (low u) ⋆ T (carry s b)=T b := by rw [T_add];exact congrArg T (carry_right _ _)
  have ht : T b ⋆ T (low m-a-b) ⋆ T a=T (low m) := by
    rw [T_add,T_add,show b+(low m-a-b)+a=low m by dsolve]
  change (T (carry true a) ⋆ T (low l)) ⋆ f ⋆ T (low m) ⋆ f ⋆ (T (low u) ⋆ T (carry s b)) =
      T a ⋆ f ⋆ (T b ⋆ T (low m-a-b) ⋆ T a) ⋆ f ⋆ T b
  rw [hf,hg,ht]

theorem Same.recursion (h : Same P z l m u v) :
    let s := z ^^ parity (P 0)
    let a := leftEnd z l
    let b := rightEnd s u
    Recurs (U P a b) (low m-a-b) (carry false a+low v+carry (!s) b) := by
  intro s a b
  have he : bit a=(!z) := bit_left _ _
  have hf : bit b=(!s) := bit_right _ _
  have er : (bit a ^^ parity (P 0) ^^ bit b) = false := by
    rw [he,hf];unfold s; cases z <;> cases parity (P 0) <;> rfl
  have hn := ((nodeT a).join (source P)).join (nodeT b)
  rw [er] at hn
  refine ⟨hn.1,?_⟩
  intro x xs
  rw [show U P a b = T a ⋆ applyW P [0] ⋆ T b from rfl,hn.2]
  cases x
  · have hs : ((!z) ^^ parity (P 0)) = (!s) := by
      unfold s;cases z <;> cases parity (P 0) <;> rfl
    simp only [he,Bool.false_xor,hs,h.passive,h.toShape.T_low _ h.hv,T_add]
    rfl
  · have hs : (true ^^ bit a)=z := by rw [he];simp
    simp only [←Bool.xor_assoc,hs,h.active,apply_append,h.toShape.T_low _ h.hl,h.toShape.T_low _ h.hm,
      h.toShape.T_low _ h.hu]
    exact congrArg (List.cons _) (congrFun (U_active (applyW P [0]) z s l m u) xs)

theorem Same.nonzero (h : Same P z l m u v)
    (hd : low m-leftEnd z l-rightEnd (z ^^ parity (P 0)) u ≠ 0) :
    HasClass P .I := by
  let a := leftEnd z l
  let b := rightEnd (z ^^ parity (P 0)) u
  obtain ⟨n,d,hn⟩ := Recurs.finite h.recursion hd
  have he : T (-a) ⋆ U P a b ⋆ T (-b) = applyW P [0] := by
    change (T (-a) ⋆ T a) ⋆ applyW P [0] ⋆ (T b ⋆ T (-b)) = _
    rw [T_add,T_add,show -a+a=0 by dsolve,show b+ -b=0 by dsolve,T_zero]
    rfl
  have hg := ((gradeT (-a) n).add hn).add (gradeT (-b) n)
  rw [he] at hg
  exact grade_class h.toShape hg

end ClockSpectra.RadixGeneral
