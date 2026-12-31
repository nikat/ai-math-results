import MSSC.KeyCore
import MSSC.ShiftStart
import MSSC.ShiftFinish

/-! The mask address loop shares the quota source across all its calls.
A moving occurrence contributes at each address where it passes. -/
namespace MSSC.RAM.Flow.ShiftK
open Covering Covering.Tier AxisK

variable {n β k q Q a d H W A : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

def stable (s : Plan n) (d j : Nat) := KeyK.kept j ∧
  (j < d-3 ∨ j = d+1 ∨ d+3 ≤ j ∧ j < ShapeK.base s d ∨ KeyK.within s d ≤ j)

def Frame (s : Plan n) (d : Nat) (m t : Mem) := ∀ j, stable s d j → t j = m j

structure Shared (β k q Q : Nat) (f g h : Table n) (m : Mem) (d : Nat) : Prop where
  ptr : m 49 = d
  num : m (d+1) = s.B.length
  first : ShapeK.Source m (ShapeK.srcA d) s.testQuota s.tp
  second : ShapeK.Source m (ShapeK.srcC d s.B.length n) (fun _ => 0) s.jp
  prepared : AxisK.Prepared β k q f g h s.r m
  modulus : m 46 = Q

theorem transfer (rd : Shared s β k q Q f g h m d) (lo : 135*2^n ≤ d-3)
    (fr : Frame s d m t) : Shared s β k q Q f g h t d := by
  have pos := Nat.two_pow_pos n
  have base := ShapeK.base_eq (s:=s) (d:=d)
  have same (i : Nat) (hi : i = 49 ∨ i = 46 ∨ i = d+1 ∨ d+3 ≤ i ∧ i < ShapeK.base s d) :=
    fr i (by unfold stable KeyK.kept QuotaK.retained; omega)
  refine ⟨(same 49 (by omega)).trans rd.ptr,(same _ (by omega)).trans rd.num,
    rd.first.change ?_,rd.second.change ?_,rd.prepared.transfer ?_,(same 46 (by omega)).trans rd.modulus⟩
  · intro j hj top
    rw [ShapeK.span_tp] at top
    unfold ShapeK.srcA at hj top
    exact same j (by omega)
  · intro j hj top
    rw [ShapeK.span_jp] at top
    unfold ShapeK.srcC ShapeK.srcA at hj top
    exact same j (by omega)
  · intro j hj
    exact fr j (by unfold stable KeyK.kept QuotaK.retained; omega)

def masks (s : Plan n) (us : List (Mask.Addr s.D.bits)) :=
  us.map fun u => (mask (s.D.D u)).val

def sum (s : Plan n) (β k Q : Nat) (f g h : Table n) (us : List (Mask.Addr s.D.bits)) :=
  (us.map fun u => KeyK.total s u β k Q f g h).sum

theorem sum_bound :
    sum s β k Q f g h us ≤ us.length * (2^n * 2^n) := by
  induction us with
  | nil => simp [sum]
  | cons u us ih =>
    rw [sum,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (KeyK.total_le s u)

theorem total_bound :
    sum s β k Q f g h (addresses s.D.bits) ≤ 2^(s.D.bits+2*n) := by
  have bound := sum_bound s (us:=addresses s.D.bits) (β:=β) (k:=k) (Q:=Q) (f:=f) (g:=g) (h:=h)
  rw [addresses_length,← Nat.pow_add,← Nat.pow_add] at bound
  rw [Nat.two_mul]
  exact bound

theorem sum_eq :
    sum s β k Q f g h (addresses s.D.bits) = s.D.reports s.r s.cuts
      (fun x y z => ExactFilter.hit Q (X β k f g h s.r x+Y β k f g h s.r y-Z β k f g h s.r z)) :=
  s.hits_sum_reports Q _ _ _

theorem fit {x p : Nat} (bits : p+2 ≤ W) (cap : x ≤ 2^p) : Data W (x : Int) :=
  Nat.le_trans (Kron.width_of_pow (m:=p) (by simpa using cap)) bits

end MSSC.RAM.Flow.ShiftK
