import MSSC.Transform

/-!
Exact scalar operation counts. Each evaluation of the binary operation
on a pair of leaves costs one unit. Both recursive children are shared
by their value and count projections. The counts exclude index and
allocation costs and the arithmetic on the counters themselves.
-/
namespace MSSC.Suffix.Cube
variable {n : Nat}

def zipCounted (op : Int → Int → Int) : {n : Nat} → Cube n → Cube n → Cube n × Nat
  | 0, .leaf x, .leaf y => (.leaf (op x y), 1)
  | _+1, .fork l h, .fork a b =>
    let lo := zipCounted op l a
    let hi := zipCounted op h b
    (.fork lo.1 hi.1, lo.2 + hi.2)

theorem zipCounted_value (op : Int → Int → Int) (x y : Cube n) :
    (zipCounted op x y).1 = zip op x y := by
  induction x with
  | leaf => cases y; rfl
  | fork l h il ih => cases y; simp only [zipCounted,zip,il,ih]

theorem zipCounted_cost (op : Int → Int → Int) (x y : Cube n) :
    (zipCounted op x y).2 = 2^n := by
  induction x with
  | leaf => cases y; rfl
  | fork l h il ih =>
    cases y
    simp only [zipCounted,il,ih,Nat.pow_succ,Nat.mul_two]

def transformCounted (op : Int → Int → Int) : {n : Nat} → Cube n → Cube n × Nat
  | 0, x => (x, 0)
  | _+1, .fork l h =>
    let lo := transformCounted op l
    let hi := transformCounted op h
    let z := zipCounted op hi.1 lo.1
    (.fork lo.1 z.1, lo.2 + hi.2 + z.2)

theorem transformCounted_value (op : Int → Int → Int) (x : Cube n) :
    (transformCounted op x).1 = transform op x := by
  induction x with
  | leaf => rfl
  | fork l h il ih => simp only [transformCounted,transform,zipCounted_value,il,ih]

theorem transformCounted_cost (op : Int → Int → Int) (x : Cube n) :
    2 * (transformCounted op x).2 = n * 2^n := by
  induction x with
  | leaf => rfl
  | fork l h il ih =>
    simp only [transformCounted,zipCounted_cost,Nat.mul_add,Nat.pow_succ,
      Nat.succ_mul,Nat.mul_two]
    omega

/-- Two forward transforms, the entrywise product and the inverse. -/
def productCounted (x y : Cube n) : Cube n × Nat :=
  let u := transformCounted (· + ·) x
  let v := transformCounted (· + ·) y
  let w := zipCounted (· * ·) u.1 v.1
  let z := transformCounted (· - ·) w.1
  (z.1, u.2 + v.2 + w.2 + z.2)

theorem productCounted_value (x y : Cube n) :
    (productCounted x y).1 = mobius (zip (· * ·) (zeta x) (zeta y)) := by
  simp only [productCounted,transformCounted_value,zipCounted_value,zeta,mobius]

theorem productCounted_cost (x y : Cube n) :
    2 * (productCounted x y).2 = (3*n + 2) * 2^n := by
  simp only [productCounted,Nat.mul_add,transformCounted_cost,zipCounted_cost,
    Nat.add_mul,Nat.mul_assoc]
  omega

#guard (productCounted (.leaf 2) (.leaf 3)).2 == 1
#guard (productCounted (.fork (.leaf 1) (.leaf 2)) (.fork (.leaf 3) (.leaf 4))).2 == 5

end MSSC.Suffix.Cube
