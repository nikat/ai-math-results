import MSSC.ChunkBatch

/-! Contract for consuming one structural key. The potential pays
for the pending reports. The remaining list can be permuted so
keys can run in descending order without a reversal on the RAM. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier AxisK

variable {n β k q Q d b H W r a y B price : Nat} {f g h : Table n} {m t : Mem}
    {s : Plan n} {c : Cmd}

structure Contract (s : Plan n) (β k q Q : Nat) (f g h : Table n)
    (pos : 0 < Q) (H W d y a B price : Nat) (c : Cmd) where
  low : 135*2^n ≤ a
  high : a ≤ y
  endAt : a+2*B ≤ d-6
  I : Mem → List OrderK.Report → Prop
  credit : Mem → Nat
  perm : ∀ {m xs ys}, I m xs → xs.Perm ys → I m ys
  carry : ∀ {m t xs}, I m xs → ShiftK.Frame s d m t → I t xs ∧ credit t = credit m
  step : ∀ (u : Mask.Addr s.D.bits) {m : Mem} {r : Nat} {ys : List OrderK.Report},
    KeyK.KeyReady s u β k q Q f g h m d →
    m 2 = 0 → m 3 = 1 → m 43 = ↑(r+1 : Nat) → r < 2^n → m (d-1) = y →
    I m (PayK.expected s u β k q pos f g h r ++ ys) →
    ∃ t l, l + credit t ≤
      2*KeyK.bound s (digits n β q) u r + 16 +
        price*(PayK.expected s u β k q pos f g h r).length + credit m ∧
      Eval H W c m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 43 = r ∧
      I t ys ∧ PayK.KeyFrame s d a B m t

end MSSC.RAM.Flow.ChunkK
