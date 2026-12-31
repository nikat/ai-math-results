import MSSC.CellSumTags

/-! A reporting scan preserves shared inputs and all masks. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier AxisK ShiftK

variable {n β k q Q a b d H W A N : Nat} {f g h : Table n} {m t : Mem}
  (s : Plan n) {us : List (Mask.Addr s.D.bits)}

def ScanFrame (s : Plan n) (d b N : Nat) (m t : Mem) :=
  ∀ j, ShiftK.stable s d j → j ≠ 55 → j < b ∨ b+2*N ≤ j → t j = m j

theorem scan_carry (rd : Shared s β k q Q f g h m d) (lo : 135*2^n ≤ b)
    (sep : b+2*N ≤ d-3)
    (fr : ScanFrame s d b N m t) : Shared s β k q Q f g h t d := by
  have pos := Nat.two_pow_pos n
  have base := ShapeK.base_eq (s:=s) (d:=d)
  have same (i : Nat) (hi : i = 49 ∨ i = 46 ∨ i = d+1 ∨ d+3 ≤ i ∧ i < ShapeK.base s d) :=
    fr i (by unfold stable KeyK.kept QuotaK.retained; omega) (by omega) (by omega)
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
    exact fr j (by unfold stable KeyK.kept QuotaK.retained; omega) (by omega) (by omega)

def outputs (β k q : Nat) (pos : 0 < Q) (f g h : Table n) (us : List (Mask.Addr s.D.bits)) :=
  us.flatMap (CellSumK.addressTags s pos (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)
    (digits n β q))

def batch (u : Mask.Addr s.D.bits) (β k q : Nat) (pos : 0 < Q) (f g h : Table n) :=
  CellSumK.addressTags s pos (X β k f g h s.r) (Y β k f g h s.r) (Z β k f g h s.r)
    (digits n β q) u

end MSSC.RAM.Flow.PayK
