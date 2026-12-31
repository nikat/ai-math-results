import MSSC.MomentTest

/-! Linear word width for the signed sums, including intermediates of
the per-label subtraction before applying the kernel identity. -/
namespace MSSC.RAM.Flow.MomentK
open Covering Covering.Join Covering.Bundle Mixed ExactFilter DonorK

theorem abs_sum {α : Type} (xs : List α) (f : α → Int) {b : Nat}
    (bound : ∀ a ∈ xs, (f a).natAbs ≤ b) : (xs.map f).sum.natAbs ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add (bound x List.mem_cons_self)
      (ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))))

variable {n V W : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i : Nat)
    (l : Label n) (pos : 0 < V) (d : Nat) {zs : Mask.Addr (p.stage i).D.bits → List OrderK.Report}

local notation "X₀" => AxisK.X β k f g h p.plan.r
local notation "Y₀" => AxisK.Y β k f g h p.plan.r
local notation "Z₀" => AxisK.Z β k f g h p.plan.r
local notation "R₀" => residual β f g k h
local notation "τ" => ExactFilter.trial R₀ V
local notation "P₀" => residualPayload X₀ Y₀ Z₀
local notation "kept" => List.filter (Cells.Trial.keep τ) (p.plan.cellCuts p.field l)
local notation "U₀" => dense unitPayload l p β k f g h i V
local notation "A₀" => dense (product X₀ (fun _ => 1)) l p β k f g h i V
local notation "B₀" => dense (product (fun _ => 1) Y₀) l p β k f g h i V

theorem cell_length (whole : p.plan.Whole p.field) (hl : l ∈ p.plan.cellKeys p.field) :
    (p.plan.cellCuts p.field l).length ≤ 2^n :=
  Nat.le_trans (Nat.le_of_eq (p.plan.fiber_capacity p.field whole hl)) (p.plan.capacity_le _)

theorem source_length (whole : p.plan.Whole p.field) (hl : l ∈ p.plan.cellKeys p.field)
    (γ : Mask.Addr (p.stage i).D.bits) :
    (sources p i l γ).length ≤ 2^((p.stage i).D.bits+n) := by
  unfold sources
  apply Nat.le_trans (List.length_filter_le ..)
  simp only [List.length_flatMap,List.length_map,List.map_const',List.sum_replicate_nat,
    addresses_length,rights,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (cell_length p l whole hl)

theorem dense_bound (V : Nat) (whole : p.plan.Whole p.field) (hl : l ∈ p.plan.cellKeys p.field)
    (P : Payload n) {b : Nat} (small : ∀ e r t, (P e r t).natAbs ≤ 2^b) :
    (dense P l p β k f g h i V).natAbs ≤ 2^((p.stage i).D.bits+n+b) := by
  rw [←source_eq p β k f g h i V l (Mask.zeroAddr _) P,Nat.pow_add _ _ b]
  refine Nat.le_trans (abs_sum _ _ ?_) (Nat.mul_le_mul_right _ (source_length p i l whole hl _))
  intro x _
  unfold sourceValue
  split
  · exact small _ _ _
  · exact Nat.zero_le _

def width (n β t : Nat) := t+2*n+β+10

theorem limits (whole : p.plan.Whole p.field) (hl : l ∈ p.plan.cellKeys p.field)
    (ok : InRange β k h) (perm : Reports pos d p β k f g h i zs)
    (bits : width n β (p.stage i).D.bits ≤ W) :
    Limits W U₀ A₀ B₀ (Z₀ l.1) (recovered p.field P₀ l (p.stage i).D zs)
      (recovered p.field unitPayload l (p.stage i).D zs) (kept).length := by
  let t := (p.stage i).D.bits
  let e := t+n+(n+β+6)
  have room : e+4 ≤ W := by unfold e t; unfold width at bits; omega
  have fit {x : Int} (le : x.natAbs ≤ 2^e+2^e+2^e) : Data W x := by
    have bound : x.natAbs ≤ 2^(e+2) := by
      rw [Nat.pow_succ,Nat.pow_succ]; omega
    exact Nat.le_trans (Kron.width_of_pow bound) room
  have u : (U₀).natAbs ≤ 2^(t+n) :=
    dense_bound p β k f g h i l V whole hl _ (b:=0) (fun _ _ _ => Nat.le_refl _)
  have x : (A₀).natAbs ≤ 2^e := by
    apply dense_bound p β k f g h i l V whole hl _ (b:=n+β+6)
    intro E J T
    simp only [product,Int.mul_one]
    exact AxisK.shiftedX_bound f g ok.1 ok.2 _ E
  have y : (B₀).natAbs ≤ 2^e := by
    apply dense_bound p β k f g h i l V whole hl _ (b:=n+β+6)
    intro E J T
    simp only [product,Int.one_mul]
    exact AxisK.shiftedY_bound f g ok.1 ok.2 _ J
  have z : (Z₀ l.1 * U₀).natAbs ≤ 2^e := by
    rw [Int.natAbs_mul,Nat.mul_comm,show e = t+n+(n+β+6) from rfl,Nat.pow_add _ _ (n+β+6)]
    exact Nat.mul_le_mul u (AxisK.shiftedZ_bound f g ok.1 ok.2 _ l.1)
  have xy := Nat.le_trans (Int.natAbs_add_le ..) (Nat.add_le_add x y)
  have len : (kept).length ≤ 2^n :=
    Nat.le_trans (List.length_filter_le ..) (cell_length p l whole hl)
  have ker : (p.stage i).D.kernel l.2 ≤ 2^t :=
    Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq (addresses_length _))
  refine ⟨fit (by omega),fit (by omega),fit (Nat.le_trans (Int.natAbs_sub_le ..)
    (Nat.add_le_add xy z)),?_,?_,?_⟩
  · rw [←three,moment_corrected p β k f g h i l pos d hl perm]
    apply Nat.le_trans (Kron.width_of_pow (m:=t+(n+(n+β+7))) ?_) (by unfold e at room; omega)
    rw [Int.natAbs_mul,Int.natAbs_natCast,Nat.pow_add 2 t,Nat.pow_add 2 n (n+β+7)]
    exact Nat.mul_le_mul ker (Nat.le_trans (abs_sum _ _ (fun x _ =>
      Nat.le_of_lt (genuine_bound β f g k h ok x))) (Nat.mul_le_mul_right _ len))
  · rw [count_corrected p β k f g h i l pos d hl perm]
    apply Nat.le_trans (Kron.width_of_pow (m:=t+n) ?_) (by unfold e at room; omega)
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,Nat.pow_add]
    exact Nat.mul_le_mul ker len
  · exact ShiftK.fit (by unfold e at room; omega) len

end MSSC.RAM.Flow.MomentK
