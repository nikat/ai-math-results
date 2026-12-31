import MSSC.ChoosePieces
import MSSC.ChooseLoop
import MSSC.ChooseLoad

/-! Every piece stores its length, quota and radix before the list
of coordinate weights. The outer rank is divided by this radix. -/
namespace MSSC.RAM.Flow.QuotaK
open Covering.Quota

variable {H W n a b r h q C S v w i j N : Nat} {m t : Mem}
  {xs ys : List Nat}

variable {p : Piece} {ps : List Piece}

def cells (ps : List Piece) := 3*ps.length + width ps

def Input (m : Mem) (a : Nat) : List Piece → Prop
  | [] => True
  | p::ps => m a = p.weights.length ∧ m (a+1) = p.need ∧ m (a+2) = p.count ∧
      Tape m (a+3) p.weights ∧ Input m (a+3+p.weights.length) ps

theorem Input.change (src : Input m a ps)
    (same : ∀ i, a ≤ i → i < a+cells ps → t i = m i) : Input t a ps := by
  induction ps generalizing a with
  | nil => trivial
  | cons p ps ih =>
    obtain ⟨r,h,c,ws,tail⟩ := src
    unfold cells at same
    rw [List.length_cons,width_cons] at same
    exact ⟨(same _ (by omega) (by omega)).trans r,(same _ (by omega) (by omega)).trans h,
      (same _ (by omega) (by omega)).trans c,tape_congr ws (fun i l u => same i (by omega) (by omega)),
      ih tail (fun i l u => same i (by omega) (by unfold cells at u; omega))⟩

structure Control (m : Mem) (a r q v : Nat) : Prop where
  zero : m 2 = 0
  one : m 3 = 1
  ptr : m 17 = a
  acc : m 18 = v
  left : m 20 = r
  index : m 21 = q

def Fixed (m t : Mem) := ∀ j, j < 11 ∨ 21 < j → t j = m j

def read := Cmd.seq load rank

theorem read_eval (h : Control m a (r+1) q v) (src : Input m a (p::ps))
    (pos : 0 < p.count) (lt : q < 2^n) (size : p.weights.length ≤ n)
    (bits : 2*n+4 ≤ W) (lo : 80 ≤ a) (last : Addr H W (a+3)) (left : Addr H W r) :
    ∃ t, Eval H W read m t 11 ∧ Cursor t (a+3) p.weights.length p.need (q%p.count) v ∧
      t 20 = r ∧ t 21 = ↑(q/p.count : Nat) ∧ Fixed m t := by
  obtain ⟨len,need,count,_,_⟩ := src
  have cap : p.count ≤ 2^n := Nat.le_trans (ways_le _ _) (Nat.pow_le_pow_right (by decide) size)
  have valid := (ways_pos _ _).mp pos
  have : n < 2^n := Nat.lt_two_pow_self
  have fit (i : Nat) (hi : i ≤ 2^n) : Data W (i : Int) :=
    Nat.le_trans (Kron.width_of_pow (m:=n) (by simpa using hi)) (by omega)
  obtain ⟨s,ev,x,y,c,ptr,fr⟩ := load_eval h.ptr h.one len need count lo last
    (fit _ (by omega)) (fit _ (by omega)) (fit _ cap)
  have same (j : Nat) (hj : j < 11 ∨ 17 < j) := fr j (by omega) (by omega) (by omega) (by omega)
  obtain ⟨t,run,index,next,rem,keep⟩ := rank_eval c
    ((same _ (by decide)).trans h.index) ((same _ (by decide)).trans h.left)
    ((same _ (by decide)).trans h.zero) ((same _ (by decide)).trans h.one) pos lt
    (by omega) (last.down (by omega)) left
  have pre (j : Nat) (hj : j < 14 ∨ 16 < j ∧ j < 20 ∨ 21 < j) :=
    keep j (by omega) (by omega) (by omega) (by omega) (by omega)
  have old (j : Nat) (hj : j < 11 ∨ j = 18 ∨ 21 < j) :=
    (pre j (by omega)).trans (same j (by omega))
  exact ⟨_,ev.seq run,⟨(old _ (by decide)).trans h.zero,(old _ (by decide)).trans h.one,
    (pre _ (by decide)).trans x,(pre _ (by decide)).trans y,(pre _ (by decide)).trans c,
    index,(pre _ (by decide)).trans ptr,(old _ (by decide)).trans h.acc⟩,rem,next,
    fun j hj => old j (by omega)⟩

end MSSC.RAM.Flow.QuotaK
