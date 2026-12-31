import MSSC.PackGaussRead

/-! RAM evaluation of one coordinate involution. One extra bit is
permitted during the test even when all w pivots have been used. -/
namespace MSSC.Edition2.Gauss
open Binary
variable {I : Type} {S : Scope I} {w a i r c v : I → Nat}

theorem read_part (width : Reads S w) (bits : Reads S a) (idx : Reads S i)
    (W : Poly S.n w) (P : Poly S.n i) :
    Reads S (fun x => part (w x) (a x) (i x)) :=
  (bits.div ((Reads.const _ 2).power (width.mul idx) (W.mul P))).mod
    ((Reads.const _ 2).power width W)

theorem read_row (width : Reads S w) (bits : Reads S a) (idx : Reads S i)
    (W : Poly S.n w) (P : Poly S.n i) :
    Reads S (fun x => row (w x) (a x) (i x)) :=
  width.min (read_part width bits ((Reads.const _ 2).mul idx) W ((Poly.const _ 2).mul P))

theorem read_col (width : Reads S w) (bits : Reads S a) (idx : Reads S i)
    (W : Poly S.n w) (P : Poly S.n i) :
    Reads S (fun x => col (w x) (a x) (i x)) :=
  read_part width bits (((Reads.const _ 2).mul idx).add (.const _ 1)) W
    (((Poly.const _ 2).mul P).add (.const _ 1))

theorem read_pivot (width : Reads S w) (W : Poly S.n w)
    (pos : Reads S r) (key : Reads S c) (value : Reads S v)
    (hr : ∀ x, r x ≤ w x) (hc : ∀ x, c x < 2^w x) (hv : ∀ x, v x < 2^w x) :
    Reads S (fun x => pivot (r x) (c x) (v x)) := by
  have R := W.le hr
  have power := (Reads.const _ 2).power pos R
  have top := read_log width W key hc
  have posbit := value.bit pos R
  have colbit := key.bit pos R
  have topbit := value.bit top (W.le fun x => log_le (hc x))
  have mark := colbit.ite_eq (.const _ 1) (.const _ 0) topbit
  have select := (posbit.add mark).mod (.const _ 2)
  have next := width.add (.const _ 1)
  have P := W.add (.const _ 1)
  have grow (x : I) : 2^w x < 2^(w x+1) := by
    rw [Nat.pow_succ]
    have := Nat.two_pow_pos (w x)
    omega
  have low (x : I) := Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (hr x)) (grow x)
  have high (x : I) := Nat.lt_trans (hc x) (grow x)
  have diff := power.xor key next P low high
  have mask := value.xor diff next P (fun x => Nat.lt_trans (hv x) (grow x))
    (fun x => Nat.xor_lt_two_pow (low x) (high x))
  apply (key.ite_lt power value (select.ite_eq (.const _ 1) mask value)).congr
  intro x
  have h (u z l : Nat) :
      ((u%2+(if z%2 = 1 then 0 else l%2))%2 = 1) ↔
      (decide (u%2 = 1) ^^ (if decide (z%2 = 1) then false else decide (l%2 = 1))) = true := by
    rcases Nat.mod_two_eq_zero_or_one u with hu|hu <;>
      rcases Nat.mod_two_eq_zero_or_one z with hz|hz <;>
      rcases Nat.mod_two_eq_zero_or_one l with hl|hl <;> simp [hu,hz,hl]
  simp only [pivot,parity,Nat.testBit_eq_decide_div_mod_eq,h]

theorem read_move (width : Reads S w) (bits : Reads S a) (idx : Reads S i)
    (W : Poly S.n w) (P : Poly S.n i) (value : Reads S v) (hv : ∀ x, v x < 2^w x) :
    Reads S (fun x => move (w x) (a x) (i x) (v x)) :=
  read_pivot width W (read_row width bits idx W P) (read_col width bits idx W P)
    value (fun _ => Nat.min_le_left ..) (fun _ => part_lt ..) hv

end MSSC.Edition2.Gauss
