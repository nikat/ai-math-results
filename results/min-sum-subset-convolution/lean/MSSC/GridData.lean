import MSSC.SweepCore

/-! A compressed stream consists of two lists of offsets. Each pair
of entries determines both a tensor index and a signed input address. -/
namespace MSSC.RAM.Flow.GridK
open Kron HistK SweepK

variable {p q n H W a b z h L w y x u v r k s d V : Nat} {m t : Mem}
    {xs ys : List (Nat × Nat)} {P : Nat × Nat → Nat × Nat → Point p n}
    {e f : Nat × Nat}

def points (P : Nat × Nat → Nat × Nat → Point p n) (xs ys : List (Nat × Nat)) :=
  xs.flatMap fun e => ys.map (P e)

theorem points_length : (points P xs ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp [points]
  | cons a as ih =>
    unfold points at ih ⊢
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,
      Nat.add_comm]

structure Valid (W z : Nat) (m : Mem) (P : Nat × Nat → Nat × Nat → Point p n)
    (e f : Nat × Nat) : Prop where
  idx : (index (P e f).1).val = e.1+f.1
  val : m (e.2+f.2) = (P e f).2.1
  unit : (P e f).2.2 = 1
  lo : 80 ≤ e.2+f.2
  hi : e.2+f.2 < z
  fit : Data W (↑(e.1+f.1 : Nat))
  data : Data W (P e f).2.1

theorem Valid.change (rd : Valid W z m P e f) (le : z ≤ y)
    (same : ∀ i, 80 ≤ i → i < z → t i = m i) : Valid W y t P e f :=
  { rd with val := (same _ rd.lo rd.hi).trans rd.val, hi := Nat.lt_of_lt_of_le rd.hi le }

theorem stream_append {as bs : List (Point p n)}
    (front : Stream m z as) (back : Stream m (z+3*as.length) bs) :
    Stream m z (as ++ bs) := by
  induction as generalizing z with
  | nil => simpa using back
  | cons e as ih =>
    rw [List.length_cons,show z+3*(as.length+1) = z+3+3*as.length by omega] at back
    exact ⟨front.1,front.2.1,front.2.2.1,ih front.2.2.2 back⟩

end MSSC.RAM.Flow.GridK
