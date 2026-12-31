import MSSC.PackSearchKey

/-! Sum each of the two list lengths and their product over the
actual loop of search keys. Each tuple of local keys contributes
independent factors, while the split and suffix counters repeat
the same value. -/
namespace MSSC.Edition2.Dense.SearchKey
open Pack Block Masks Join Kron Covering.Quota

private theorem repeat_right (a b : Nat) (f : Fin a → Int) :
    (total (a*b) fun i => f (leftFin i)) = total a f * ↑b := by
  rw [total_pair]
  simp only [leftFin_pairFin,total,Rounds.sum_const,List.length_finRange,mul_accum]
  exact Int.mul_comm ..

private theorem group (a b c d e : Nat) (f : Fin a → Fin c → Int) :
    (total (a*b*c*d*e) fun i =>
      f (leftFin (leftFin (leftFin (leftFin i)))) (rightFin (leftFin (leftFin i)))) =
      (total a fun x => total c (f x)) * ↑b * ↑d * ↑e := by
  rw [repeat_right _ _ (fun i => f (leftFin (leftFin (leftFin i))) (rightFin (leftFin i))),
    repeat_right _ _ (fun i => f (leftFin (leftFin i)) (rightFin i)),total_pair]
  simp only [leftFin_pairFin,rightFin_pairFin]
  rw [repeat_right _ _ (fun i => total c (f i))]

private theorem size_mul {n : Nat} (x y : Fin n → Nat) :
    Radix.size (fun i => x i * y i) = Radix.size x * Radix.size y := by
  induction n with
  | zero => simp [Radix.size_zero]
  | succ n ih =>
    rw [Radix.size_succ,Radix.size_succ x,Radix.size_succ y,
      ih (fun j => x j.succ) (fun j => y j.succ)]
    ac_rfl

variable {m d r : Nat} {p : Sheet m d r} {v : Pattern p}

private def cost (f : Slice → Nat) (x : SearchKey v) :=
  f x.front * Radix.size (fun j => f (x.tile j))

private theorem aggregate (v : Pattern p) (w : Binary.Zone)
    (f : Slice → Nat) (sum : Binary.Zone → Nat → Nat)
    (outer : ∀ z a, nsum (fun k => f (slice z a k)) (2^z.n) = sum z a)
    (inner : ∀ a, (List.ofFn fun k => f (p.tile a k)).sum = sum w (p.shift a)) :
    (total (count v) fun i => ↑(cost f (get i))) =
      ↑(v.weight w sum * r^v.b * ways v.D v.Y * p.cuts^v.b) := by
  let term := fun a : Fin (2^v.t-1) =>
    fun j : Fin v.b => fun k => f (p.tile (Little.addr p.L.t (v.localCode (a.val+1)) j) k)
  let val := fun a : Fin (2^v.t-1) => fun i : Fin (2^v.z.n * (2^m)^v.b) =>
    (↑(f (slice v.z (v.delta (a.val+1)) (leftFin i).val) *
       Radix.size (fun j => term a j (Little.digits (rightFin i) j))) : Int)
  have row (a : Fin (2^v.t-1)) :
      total _ (val a) = ↑(v.weightAt w sum (a.val+1)) := by
    rw [total_pair]
    simp only [val,leftFin_pairFin,rightFin_pairFin,Int.natCast_mul]
    let bound := fun k => f (slice v.z (v.delta (a.val+1)) k)
    let z := fun i : Fin ((2^m)^v.b) =>
      (↑(Radix.size (fun j => term a j (Little.digits i j))):Int)
    have rowSum (i : Fin (2^v.z.n)) :
        (total _ fun k => (bound i.val : Int)*z k) = ↑(bound i.val)*total _ z :=
      mul_accum _ _ _
    refine (total_congr rowSum).trans ?_
    have fold : (total _ fun i : Fin (2^v.z.n) => (bound i.val : Int) * total _ z) =
        (total _ fun i : Fin (2^v.z.n) => ↑(bound i.val)) * total _ z := accum_mul _ _ _
    rw [fold,total_nsum _ bound]
    have prod : total _ z = ↑((List.ofFn fun j => (List.ofFn (term a j)).sum).prod) :=
      total_product (term a)
    rw [prod,Pattern.weightAt,Int.natCast_mul]
    simp only [term,bound,outer,inner]
  refine (group _ _ _ _ _ val).trans ?_
  rw [total_congr row,total_nsum _ (fun i => v.weightAt w sum (i+1))]
  simp only [Pattern.weight,Int.natCast_mul]

theorem right_le (x : SearchKey v) : x.right ≤ 2^(v.z.n+m*v.b) := by
  rw [right,Nat.pow_add,Nat.pow_mul]
  exact Nat.mul_le_mul x.front.right_le (Radix.size_le (fun j => p.tileRightLe _ _))

variable (v : Pattern p) (w : Binary.Zone) (width : w.n = m)
    (first : w.i = p.L.need) (second : w.j = p.L.q)
include width first second

theorem left_total :
    (total (count v) fun i => ↑(get i).left) = ↑(v.leftPrice w) := by
  have h := aggregate v w Slice.left sumLeft (fun _ _ => rfl)
    (fun a => p.tileSumLeft a w width first second)
  have eq : (total (count v) fun i => ↑(get i).left) =
      (total (count v) fun i => ↑(cost Slice.left (get i))) * ↑(ways (v.D-v.Y) v.X) := by
    simp only [left,Int.natCast_mul]
    exact accum_mul _ _ _
  rw [eq,h,← Int.natCast_mul,Nat.mul_right_comm _ (p.cuts^v.b)]
  rfl

theorem right_total :
    (total (count v) fun i => ↑(get i).right) = ↑(v.rightPrice w) :=
  aggregate v w Slice.right sumRight (fun _ _ => rfl)
    (fun a => p.tileSumRight a w width first second)

theorem pair_total :
    (total (count v) fun i => ↑((get i).left * (get i).right)) = ↑(v.pairPrice w) := by
  let f := fun x : Slice => x.left * x.right
  have h := aggregate v w f sumPairs (fun _ _ => rfl)
    (fun a => p.tileSumPairs a w width first second)
  have cost_eq (x : SearchKey v) :
      x.left*x.right = cost f x * ways (v.D-v.Y) v.X := by
    change _ = x.front.left*x.front.right*Radix.size (fun j => x.lhs j*x.rhs j) * _
    rw [left,right,size_mul]
    ac_rfl
  have eq : (total (count v) fun i => ↑((get i).left * (get i).right)) =
      (total (count v) fun i => ↑(cost f (get i))) * ↑(ways (v.D-v.Y) v.X) := by
    simp only [cost_eq,Int.natCast_mul]
    exact accum_mul _ _ _
  rw [eq,h,← Int.natCast_mul,Nat.mul_right_comm _ (p.cuts^v.b)]
  rfl

end MSSC.Edition2.Dense.SearchKey
#print axioms MSSC.Edition2.Dense.SearchKey.left_total
#print axioms MSSC.Edition2.Dense.SearchKey.right_total
#print axioms MSSC.Edition2.Dense.SearchKey.pair_total
