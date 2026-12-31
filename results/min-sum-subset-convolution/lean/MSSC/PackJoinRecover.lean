import MSSC.PackJoinCodes

/-! Invert a valid displacement without making a choice of index. -/
namespace MSSC.Edition2.Masks.Join
open MSSC.Edition2.Suffix

variable {n d e o j u : Nat}

theorem inverse_bits (a : Apart n o j) (b : e = remainder n o j ^^^ change n d j)
    (hu : u < n) :
    let k := keyLeft n d e o
    let x := leftIndex n d e
    let y := rightIndex d j
    cell x u ≤ cell (vacant n d k) u ∧ cell y u ≤ cell (mobile n d k) u ∧
      cell (first d k x) u = cell e u ∧ cell (other n d k x) u = cell o u ∧
      cell (second n d k y) u = cell j u := by
  subst e
  dsimp only
  simp only [keyLeft,leftIndex,rightIndex,first,other,second,common,fixed,mobile,vacant,
    change,remainder,xor_bit,and_bit,off _ hu]
  have aa := a u hu
  rcases binary d u with p|p <;> rcases binary o u with q|q <;> rcases binary j u with r|r <;>
    simp [p,q,r] at aa ⊢

theorem inverse (he : e < 2^n) (ho : o < 2^n) (hj : j < 2^n)
    (a : Apart n o j) (b : e = remainder n o j ^^^ change n d j) :
    let k := keyLeft n d e o
    let x := leftIndex n d e
    let y := rightIndex d j
    Sub n x (vacant n d k) ∧ Sub n y (mobile n d k) ∧
      first d k x = e ∧ other n d k x = o ∧ second n d k y = j :=
  let hk := keyLeft_lt he ho d
  let hx := leftIndex_lt he d
  let hy := rightIndex_lt hj d
  ⟨fun _ hu => (inverse_bits a b hu).1,fun _ hu => (inverse_bits a b hu).2.1,
    ext (first_lt hk hx d) he (fun _ hu => (inverse_bits a b hu).2.2.1),
    ext (other_lt hk hx d) ho (fun _ hu => (inverse_bits a b hu).2.2.2.1),
    ext (second_lt hk hy d) hj (fun _ hu => (inverse_bits a b hu).2.2.2.2)⟩

theorem remainder_count (a : Apart n o j) :
    ones n (remainder n o j) + (ones n o + ones n j) = n := by
  rw [union_count a.sum]
  exact flip_ones ..

theorem unmoved (d o n j : Nat) :
    remainder n o j ^^^ change n d j = remainder n o j ↔ change n d j = 0 := by
  constructor
  · intro eq
    have t := congrArg (fun v => remainder n o j ^^^ v) eq
    simp [← Nat.xor_assoc] at t
    exact t
  · intro h;rw [h,Nat.xor_zero]

end MSSC.Edition2.Masks.Join
