import MSSC.FlowRoute

/-!
A valid cut has nonnegative excess over twice the current minimum.
Excess zero or one certifies a minimizer with the corresponding digit
sum. A nonminimal cut contributes at least two units of excess.
-/
namespace MSSC.RAM.Flow.Walk
open Refine

def delta (β k : Nat) {n : Nat} (f g : Table n) (m : Mem) (i a : Index n) : Int :=
  Scale.word β k f a + Scale.word β k g (other i a) - 2*m (recordAddr n i.val)

variable {n β k W : Nat} {f g : Table n} {m : Mem} {i a : Index n}

theorem delta_nonneg (cur : Scale.Scaled β k f g m) (ha : Valid i a) :
    0 ≤ delta β k f g m i a := by
  have best := (cur.minima i).2 a ha
  dsimp only at best
  have lo := (bit_bound β k f a).1
  have hi := (bit_bound β k g (other i a)).1
  unfold delta Scale.word
  omega

theorem delta_eq_tag (cur : Scale.Scaled β k f g m) (ha : Valid i a)
    {b : Int} (hb : b ≤ 1) :
    delta β k f g m i a = b ↔
      pref β k f a + pref β k g (other i a) = m (recordAddr n i.val) ∧
      bit β k f a + bit β k g (other i a) = b := by
  have best := (cur.minima i).2 a ha
  dsimp only at best
  have lo := (bit_bound β k f a).1
  have hi := (bit_bound β k g (other i a)).1
  unfold delta Scale.word
  omega

/-- All the data loaded and computed before branching on the residual. -/
structure MarkData (W : Nat) (x y h : Int) : Prop where
  left : Data W x
  right : Data W y
  sum : Data W (x+y)
  min : Data W h
  twice : Data W (2*h)
  excess : Data W (x+y-2*h)
  test : Data W (x+y-2*h-1)

theorem mark_data (cur : Scale.Scaled β k f g m) (hk : k ≤ β)
    (i a : Index n) (bits : n+4*β+14 ≤ W) :
    MarkData W (Scale.word β k f a) (Scale.word β k g (other i a)) (m (recordAddr n i.val)) := by
  obtain ⟨r,_,eq⟩ := (cur.minima i).1
  dsimp only at eq
  have x := pref_bound β k f a
  have y := pref_bound β k g (other i a)
  have u := pref_bound β k f r
  have v := pref_bound β k g (other i r)
  have bx := bit_bound β k f a
  have by' := bit_bound β k g (other i a)
  unfold IsDigit at bx by'
  have cast : (2 : Int)^k = ↑((2 : Nat)^k) := by simp
  rw [cast] at x y u v
  have fit (z : Int) (b : z.natAbs ≤ 2^(k+2)) : Data W z :=
    Nat.le_trans (Kron.width_of_pow b) (by omega)
  unfold Scale.word
  constructor <;> apply fit <;> rw [Nat.pow_succ,Nat.pow_succ] <;> omega

end MSSC.RAM.Flow.Walk
