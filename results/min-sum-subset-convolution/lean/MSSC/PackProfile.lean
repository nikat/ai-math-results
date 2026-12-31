import MSSC.ProfileRateData
import MSSC.PackDigits

/-! The same rational profile formulas used in the analytic proof
generate the counts on a RAM. Inputs and outputs of the expressions
are signed RAM integers representing nonnegative naturals. -/
namespace MSSC.Edition2
open Profile

variable {I : Type} {S : Scope I} {a b u v : I → Nat}

theorem Reads.ite_le (left : Reads S a) (right : Reads S b)
    (yes : Reads S u) (no : Reads S v) :
    Reads S (fun x => if a x ≤ b x then u x else v x) := by
  apply ((Read.sub left right).ifPos no yes).congr
  intro x
  dsimp only
  split <;> split <;> omega

namespace Profile

def Coordinate (p : Point → Nat) :=
  ∀ a b c P Q R, p (combine a b c P Q R) = a*p P + b*p Q + c*p R

theorem coordinates : Coordinate Point.x ∧ Coordinate Point.y ∧ Coordinate Point.z ∧
    Coordinate Point.t ∧ Coordinate Point.lam ∧ Coordinate Point.eta :=
  ⟨fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,
    fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl,fun _ _ _ _ _ _ => rfl⟩

theorem blend {p : Point → Nat} (linear : Coordinate p) (P Q R : Point)
    {a b c : I → Nat} (x : Reads S a) (y : Reads S b) (z : Reads S c) :
    Reads S (fun i => p (combine (a i) (b i) (c i) P Q R)) :=
  (((x.mul (.const S (p P))).add (y.mul (.const S (p Q)))).add
    (z.mul (.const S (p R)))).congr fun _ => (linear ..).symm

variable {i l j : I → Nat}

theorem centre (x : Reads S i) (y : Reads S l) (z : Reads S j)
    (one : Reads S u) (two : Reads S v) :
    Reads S (fun h => if central (i h) (l h) (j h) then u h else v h) :=
  (((Reads.const S 125).mul ((Reads.const S 2).mul (y.sub x))).add
    ((Reads.const S 250).mul (z.sub y))).ite_le
    ((Reads.const S 12).mul ((x.add y).add z)) one two

theorem outside (x : Reads S i) (y : Reads S l) (z : Reads S j)
    (one : Reads S u) (two : Reads S v) :
    Reads S (fun h => if inner (i h) (l h) (j h) then u h else v h) :=
  (((Reads.const S 6).mul ((Reads.const S 2).mul (y.sub x))).add
    ((Reads.const S 125).mul (z.sub y))).ite_le
    ((Reads.const S 6).mul ((x.add y).add z)) one two

theorem denominator (x : Reads S i) (y : Reads S l) (z : Reads S j) :
    Reads S (fun h => divisor (i h) (l h) (j h)) :=
  let n := (x.add y).add z
  (centre x y z ((Reads.const S 12).mul n) (outside x y z
    ((Reads.const S 678).mul n) ((Reads.const S 119).mul n))).mul (.const S scale)

theorem numerator (D : Design) {p : Point → Nat} (linear : Coordinate p)
    (x : Reads S i) (y : Reads S l) (z : Reads S j) :
    Reads S (fun h => p (numer D (i h) (l h) (j h))) := by
  have n := (x.add y).add z
  have v := (Reads.const S 2).mul (y.sub x)
  have w := z.sub y
  have e := (Reads.const S 125).mul v
  have f := (Reads.const S 250).mul w
  have m := (Reads.const S 12).mul n
  have a := ((Reads.const S 6).mul v).add ((Reads.const S 125).mul w)
  have b := (Reads.const S 6).mul n
  have c := blend linear (recipe D).u (recipe D).e (recipe D).f (m.sub (e.add f)) e f
  have u := blend linear edgeE edgeF limitE ((Reads.const S 125).mul (b.sub a))
    ((Reads.const S (113*125)).mul w) ((Reads.const S 6).mul ((e.add f).sub m))
  have t := blend linear edgeF limitE limitF ((Reads.const S 125).mul ((Reads.const S 3).mul x))
    ((Reads.const S 119).mul v) (a.sub b)
  apply (centre x y z c (outside x y z u t)).congr
  intro h
  unfold numer
  dsimp only
  split <;> first | rfl | (split <;> rfl)

theorem rounded (D : Design) {p : Point → Nat} (linear : Coordinate p)
    (x : Reads S i) (y : Reads S l) (z : Reads S j) :
    Reads S (fun h => (i h+l h+j h)*p (numer D (i h) (l h) (j h))/divisor (i h) (l h) (j h)) :=
  (((x.add y).add z).mul (numerator D linear x y z)).div (denominator x y z)

end Profile
end MSSC.Edition2
