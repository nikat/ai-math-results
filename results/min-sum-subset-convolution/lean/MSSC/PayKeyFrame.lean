import MSSC.PayPrices

/-! A report block sits between the prepared axis tables and the fixed
input. Appending to this block preserves the data for the next key. -/
namespace MSSC.RAM.Flow.PayK
open Covering Covering.Tier AxisK

variable {n β k q Q d b N L : Nat} {f g h : Table n} {m v t : Mem}
  (s : Plan n) (u : Mask.Addr s.D.bits)

def KeyFrame (s : Plan n) (d b N : Nat) (m t : Mem) :=
  ∀ j, KeyK.kept j → j ≠ 55 → j ≠ d+2 → j < b ∨ b+2*N ≤ j →
    j < ShapeK.base s d ∨ KeyK.within s d ≤ j → t j = m j

theorem KeyFrame.carry (rd : KeyK.KeyReady s u β k q Q f g h m d)
    (lo : 135*2^n ≤ b) (sep : b+2*N ≤ d-3) (fr : KeyFrame s d b N m t) :
    KeyK.KeyReady s u β k q Q f g h t d := by
  have pos := Nat.two_pow_pos n
  have base := ShapeK.base_eq (s:=s) (d:=d)
  refine ⟨ShapeK.fixed_keep s u rd.fixed (by omega) ?_,rd.prepared.transfer ?_,
    (fr 46 (by decide) (by decide) (by omega) (by omega) (by omega)).trans rd.modulus⟩
  · intro i hi
    exact fr _ (by unfold KeyK.kept QuotaK.retained; omega) (by omega)
      (by omega) (by omega) (by omega)
  · intro i hi
    exact fr _ (by unfold KeyK.kept QuotaK.retained; omega) (by omega)
      (by omega) (by omega) (by omega)

theorem KeyFrame.append (first : KeyFrame s d b N m v)
    (next : KeyFrame s d (b+2*N) L v t) : KeyFrame s d b (N+L) m t := by
  intro j hj ne nd off away
  exact (next j hj ne nd (by omega) away).trans (first j hj ne nd (by omega) away)

theorem KeyFrame.tape {xs : List OrderK.Report} (input : OrderK.PairsTape m b xs)
    (lo : 135*2^n ≤ b) (sep : b+2*xs.length ≤ d-3)
    (fr : KeyFrame s d (b+2*xs.length) L m t) : OrderK.PairsTape t b xs := by
  have pos := Nat.two_pow_pos n
  have base := ShapeK.base_eq (s:=s) (d:=d)
  apply input.congr
  intro j hj top
  exact fr _ (by unfold KeyK.kept QuotaK.retained; omega) (by omega)
    (by omega) (.inl top) (.inl (by omega))

theorem key_price_scaled (pos : 0 < Q) (X Y Z : Table n) (a i : Nat) :
    59 * (ShapeK.keyPrice s.B.length n + s.keyCost Q X Y Z a u i +
      11*(OrderK.taggedOutput s.D u pos X Y Z s.ts s.js a i).length + 8 + 3) ≤
    60 * (KeyK.bound s a u i + 2) +
      1180*(OrderK.taggedOutput s.D u pos X Y Z s.ts s.js a i).length := by
  have bound := keyCost_scaled s pos X Y Z a u i
  unfold KeyK.bound ShapeK.keyPrice
  omega

end MSSC.RAM.Flow.PayK
