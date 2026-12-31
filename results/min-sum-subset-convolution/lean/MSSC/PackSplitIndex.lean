import MSSC.PackReindex
import MSSC.PackField

/-! Move local bit patterns through a permutation. The field
condition is on the relative address of each physical bit. -/
namespace MSSC.Edition2.Masks
open MSSC.Edition2.Suffix Covering RAM.Flow

theorem bit_ext {x y u v : Nat} (e : cell x u = cell y v) : bit x u = bit y v := by
  rw [← bit_cell,← bit_cell] at e
  cases a : bit x u <;> cases b : bit y v <;> simp [a,b] at e ⊢

theorem wt_num {n : Nat} (x : Index n) : OrbitK.wt (bitsOf x) = ones n x.val := by
  have e : (List.finRange n).map Fin.val = List.range n := by
    apply List.ext_getElem (by simp)
    intro i hi hj
    rw [List.getElem_map,List.getElem_finRange,List.getElem_range];rfl
  have h := Outer.popcount n (bit x.val)
  rw [← e,List.countP_map] at h
  refine h.trans (nsum_congr ?_)
  intro i _
  change (if bit x.val i then 1 else 0) = cell x.val i
  rw [← bit_cell]
  cases bit x.val i <;> rfl

theorem part_count {n q : Nat} (le : q ≤ n) (x : Nat) :
    ones n (x%2^q) = ones q x := by
  induction n with
  | zero => rw [show q=0 by omega];rfl
  | succ n ih =>
    by_cases h : q=n+1
    · subst q
      exact Combinations.ones_mod x (Nat.le_refl _)
    rw [ones_succ,outside (Nat.mod_lt _ (Nat.two_pow_pos _)) (by omega),Nat.add_zero]
    exact ih (by omega)

variable {m d : Nat}

def head (p : Order (m+d)) (x : Index (m+d)) := p.pull x.val % 2^m
def tail (p : Order (m+d)) (x : Index (m+d)) := p.pull x.val / 2^m
def put (p : Order (m+d)) (x y : Nat) : Index (m+d) :=
  ⟨p.push (x+2^m*y),p.push_lt _⟩

theorem head_lt (p : Order (m+d)) (x : Index (m+d)) : head p x < 2^m :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem tail_lt (p : Order (m+d)) (x : Index (m+d)) : tail p x < 2^d :=
  Binary.loose_high (p.pull_lt _)

theorem combine_lt {x y : Nat} (hx : x < 2^m) (hy : y < 2^d) : x+2^m*y < 2^(m+d) := by
  have b := Nat.mul_le_mul_left (2^m) hy
  rw [Nat.mul_succ] at b
  rw [Nat.pow_add];omega

theorem head_put (p : Order (m+d)) {x y : Nat} (hx : x < 2^m) (hy : y < 2^d) :
    head p (put p x y) = x := by
  rw [head,put,p.pull_push (combine_lt hx hy),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hx]

theorem tail_put (p : Order (m+d)) {x y : Nat} (hx : x < 2^m) (hy : y < 2^d) :
    tail p (put p x y) = y := by
  rw [tail,put,p.pull_push (combine_lt hx hy),Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hx,Nat.zero_add]

theorem put_parts (p : Order (m+d)) (x : Index (m+d)) : put p (head p x) (tail p x) = x := by
  apply Fin.ext
  simp only [put,head,tail,Nat.mod_add_div,p.push_pull x.isLt]

theorem head_bit (p : Order (m+d)) (x : Index (m+d)) (i : Fin (m+d))
    (hi : p.pos i.val < m) :
    bit (head p x) (p.pos i.val) = bitsOf x i := by
  apply bit_ext
  rw [head,mod_cell (d:=m) (v:=p.pull x.val) (by rw [Nat.mod_mod]) _ hi,
    p.pull_bit _ (p.inside i.isLt),p.get_pos i.isLt]

theorem tail_bit (p : Order (m+d)) (x : Index (m+d)) (i : Fin (m+d))
    (hi : m ≤ p.pos i.val) :
    bit (tail p x) (p.pos i.val-m) = bitsOf x i := by
  apply bit_ext
  rw [tail,cell,Nat.div_div_eq_div_mul,← Nat.pow_add,Nat.add_sub_of_le hi]
  exact (p.pull_bit _ (p.inside i.isLt)).trans (by rw [p.get_pos i.isLt])

theorem head_count (p : Order (m+d)) (x : Index (m+d)) :
    OrbitK.wt (fun i => decide (p.pos i.val < m) && bitsOf x i) = ones m (head p x) := by
  let v := put p (head p x) 0
  have eq : (fun i => decide (p.pos i.val < m) && bitsOf x i) = bitsOf v := by
    funext i
    by_cases h : p.pos i.val < m
    · rw [← head_bit p v i h,← head_bit p x i h,show head p v = head p x from
        head_put p (head_lt p x) (Nat.two_pow_pos _),decide_eq_true h,Bool.true_and]
    · have le := Nat.le_of_not_gt h
      rw [← tail_bit p v i le,show tail p v = 0 from
        tail_put p (head_lt p x) (Nat.two_pow_pos _)]
      simp [h,bit]
  rw [eq,wt_num]
  simp only [v,put,Nat.mul_zero,Nat.add_zero,p.push_count]
  exact (part_count (Nat.le_add_right m d) _).trans (Combinations.ones_mod _ (Nat.le_refl _)).symm

end MSSC.Edition2.Masks
