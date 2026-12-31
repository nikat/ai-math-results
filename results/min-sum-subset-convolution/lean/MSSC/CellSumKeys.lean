import MSSC.CellSumScale
import MSSC.CellSumJoinInput

/-! The kernel of a cell counts address masks contained in its right
prefix. Equivalently, a mask is counted when its intersection with
the complement of the right prefix vanishes. Equal masks arising from
different addresses are retained as separate entries in the tape. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier

variable {n w W : Nat} (D : MapSpec n) (J : Index n) (a : Mask.Addr D.bits)

def kernelCount (j : Nat) (xs : List Nat) :=
  xs.countP (fun u => decide (u &&& j = u))

def maskTable := (addresses D.bits).map fun u => (mask (D.D u)).val

theorem maskTable_basis : maskTable D = ShiftK.table (ShiftK.basis D) :=
  (ShiftK.table_basis D).symm

theorem maskTable_length : (maskTable D).length = 2^D.bits := by
  rw [maskTable,List.length_map,addresses_length]

theorem maskTable_lt : ∀ v ∈ maskTable D, v < 2^n := by
  intro v hv
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hv
  exact (mask (D.D u)).isLt

theorem fixed_iff_and :
    D.fixed J a ↔ (mask (D.D a)).val &&& J.val = (mask (D.D a)).val := by
  constructor
  · intro fixed
    let v : Index n := ⟨(mask (D.D a)).val &&& J.val,Nat.and_lt_two_pow _ J.isLt⟩
    suffices v = mask (D.D a) from congrArg Fin.val this
    apply index_ext
    intro i
    simp only [v,Nat.testBit_and,mask_bit]
    cases e : J.val.testBit i.val
    · rw [fixed i e]
      rfl
    · exact Bool.and_true _
  · intro eq i hi
    have bit := congrArg (fun v : Nat => v.testBit i.val) eq
    unfold bitsOf at hi
    simp only [Nat.testBit_and,mask_bit,hi,Bool.and_false] at bit
    exact bit.symm

theorem fixed_iff_zero :
    D.fixed J a ↔ (mask (D.D a)).val &&& (2^n-1-J.val) = 0 := by
  rw [←AxisK.complement_val,←disjoint_iff]
  simp only [MapSpec.fixed,bitsOf,complement_bit,Bool.not_eq_false']
  constructor
  · intro fixed j hj
    cases e : J.val.testBit j.val
    · exact False.elim (Bool.false_ne_true ((fixed j e).symm.trans hj))
    · rfl
  · intro fixed j hj
    cases e : D.D a j
    · rfl
    · exact False.elim (Bool.false_ne_true (hj.symm.trans (fixed j e)))

theorem kernelCount_eq : kernelCount J.val (maskTable D) = D.kernel J := by
  rw [kernelCount,maskTable,List.countP_map,MapSpec.kernel,← List.countP_eq_length_filter]
  exact List.countP_congr (fun u _ => by
    simp only [Function.comp_apply,decide_eq_true_eq,fixed_iff_and])

theorem kernel_zero_count :
    D.kernel J = (maskTable D).countP (fun v => decide (v &&& (2^n-1-J.val) = 0)) := by
  rw [maskTable,List.countP_map,MapSpec.kernel,← List.countP_eq_length_filter]
  exact List.countP_congr (fun u _ => by
    simp only [Function.comp_apply,decide_eq_true_eq,fixed_iff_zero])

theorem kernelCount_bounds :
    0 < kernelCount J.val (maskTable D) ∧
      kernelCount J.val (maskTable D) ≤ (maskTable D).length ∧
      kernelCount J.val (maskTable D) ∣ (maskTable D).length := by
  refine ⟨?_,List.countP_le_length,?_⟩
  · rw [kernelCount_eq]
    exact D.kernel_pos J
  · rw [kernelCount_eq,maskTable_length]
    exact kernel_dvd D J

def tablePay (xs : List Nat) (l : Join.Label n) :=
  xs.length / kernelCount l.2.val xs

variable (s : Plan n) (F : Fin n → Bool) (maps : Nat → MapSpec n) (i : Nat)

theorem stage_maskTable :
    maskTable (s.stageMap F maps i) =
      ShiftK.masks (s.stagePlan F maps i) (addresses (maps i).bits) := rfl

theorem stage_maskTable_val (u : Mask.Addr (maps i).bits) :
    (mask ((s.stageMap F maps i).D u)).val =
      (mask ((maps i).D u)).val &&& (mask F).val := by
  have eq := masked_val F (mask ((maps i).D u))
  have same : bitsOf (mask ((maps i).D u)) = (maps i).D u := funext (mask_bit _)
  rw [same] at eq
  exact eq

theorem stage_mask_count (l : Join.Label n) :
    (s.stageMap F maps i).kernel l.2 =
      ((addresses (maps i).bits).countP fun u =>
        decide (((mask ((maps i).D u)).val &&& (mask F).val) &&& (2^n-1-l.2.val) = 0)) := by
  rw [kernel_zero_count,maskTable,List.countP_map]
  apply List.countP_congr
  intro u _
  rw [Function.comp_apply,stage_maskTable_val s F maps i u]

theorem tablePay_weight :
    tablePay (n:=n) (maskTable (s.stageMap F maps i)) = weight s F maps i := by
  funext l
  rw [tablePay,maskTable_length,kernelCount_eq]
  rfl

theorem tablePay_exact (l : Join.Label n) :
    tablePay (maskTable D) l * kernelCount l.2.val (maskTable D) = 2^D.bits := by
  rw [tablePay,maskTable_length,kernelCount_eq]
  exact quotient_mul D l.2

theorem tablePay_fit (l : Join.Label n) (bits : D.bits + 2 ≤ W) :
    0 < tablePay (maskTable D) l ∧
      Data W ((maskTable D).length : Int) ∧ Data W (kernelCount l.2.val (maskTable D) : Int) ∧
      Data W (tablePay (maskTable D) l : Int) := by
  obtain ⟨pos,le,_⟩ := kernelCount_bounds D l.2
  have size := maskTable_length D
  exact ⟨Nat.div_pos le pos, ShiftK.fit bits (Nat.le_of_eq size),
    ShiftK.fit bits (Nat.le_trans le (Nat.le_of_eq size)),
    ShiftK.fit bits (Nat.le_trans (Nat.div_le_self ..) (Nat.le_of_eq size))⟩

def payKey (xs : List Nat) (l : Join.Label n) : OrderK.Triple :=
  (cellIndex l,0,tablePay xs l)

theorem stage_payKeys (keys : List (Join.Label n)) :
    keys.map (payKey (maskTable (s.stageMap F maps i))) =
      keys.map (fun l => (cellIndex l,(0 : Int),(weight s F maps i l : Int))) := by
  apply List.map_congr_left
  intro l _
  rw [payKey,tablePay_weight]

theorem payKey_fit (l : Join.Label n) (bits : 2*n ≤ w) (addr : D.bits ≤ w) :
    let x := payKey (maskTable D) l
    x.1 < 2^w ∧ x.2.1 = 0 ∧ 0 < x.2.2 ∧ x.2.2.natAbs ≤ 2^w := by
  obtain ⟨pos,le,_⟩ := kernelCount_bounds D l.2
  have range : 0 < tablePay (maskTable D) l := Nat.div_pos le pos
  refine ⟨Nat.lt_of_lt_of_le (cellIndex_lt l) (Nat.pow_le_pow_right (by decide) bits),
    rfl,by simpa [payKey] using range,?_⟩
  rw [payKey]
  change (tablePay (maskTable D) l : Int).natAbs ≤ 2^w
  rw [Int.natAbs_natCast,tablePay,maskTable_length]
  exact Nat.le_trans (Nat.div_le_self ..) (Nat.pow_le_pow_right (by decide) addr)

end MSSC.RAM.Flow.CellSumK
