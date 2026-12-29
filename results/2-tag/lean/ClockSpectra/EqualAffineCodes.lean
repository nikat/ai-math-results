import ClockSpectra.AffineThree
import ClockSpectra.EqualAffineLayout

/-! Finite-prefix proof of the common affine approximation. We use
integer numerator and denominator throughout, so signed gaps require
no extra cases. The same step exposes the error on the first level
where the approximation ceases to hold. -/
namespace ClockSpectra.EqualAffine
open Same Opposite AffineThree

def gap (P : Rules) (r : Bool) := pos P r true - pos P r false
def err (P : Rules) := gap P true - gap P false
def D (P : Rules) := gap P false + 2 * (pos P true false - pos P false false)
def delta (P : Rules) := offset P false - offset P true

def intercept (P : Rules) (g d : Int) (r : Bool) : Int :=
  let b := -d * offset P false - 2*g*pos P false false
  if r then d * offset P true + 2*b + 2*g*pos P true false else b

variable {P : Rules} {g d : Int}

theorem residual (hd : g * D P = delta P * d) (r c : Bool) :
    d * offset P r + 2*g*pos P r c + 2*intercept P g d c =
    intercept P g d r + (if r && c then 2*g*err P else 0) := by
  unfold D delta gap at hd
  cases r <;> cases c <;> simp only [intercept,err,gap,Bool.and_self,Bool.false_and,
    Bool.and_false,ite_true,Bool.false_eq_true,ite_false] <;> grind

theorem split_input (p : Mask) : ∃ x q, p = prepend x q := by
  refine ⟨p 0,shift p,?_⟩; funext i; cases i <;> rfl

theorem code_pre (x : Bool) (p : Mask) (n : Nat) :
    code false (prepend x p) (n+1) = (x.toNat : Int)+2*code false p n := by
  rw [code,Bool.false_xor]; rfl

def inc (P : Rules) (n : Nat) := op P true (shifts P 0 n)

theorem Layout.increment (h : Layout P) (i n : Nat) :
    Affine (inc P i) 1 1 i n := by
  have he := copiers h.copy (List.replicate i 0) (by simp [List.count_replicate]) n
  rw [List.length_replicate] at he
  exact he

theorem pieces_op (P : Rules) (i : L) (l u : Nat) (p : Mask) :
    op P true ((pieces i l u).flatMap P) p = inc P u (act P i (inc P l p)) := by
  rw [pieces,List.flatMap_append,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,op_append,op_append]
  rfl

theorem Layout.step (h : Layout P) (r c : Bool) (p : Mask) :
    act P (letter r) (prepend (bit P r c) p) =
    prepend (bit P r c ^^ parity (row P r))
      (inc P (right P r c) (act P (letter c) (inc P (left P r c) p))) := by
  have hs := h.shape r c
  unfold part row at hs
  rw [act,op_step,Bool.true_xor,sweep_stripe,hs,pieces_op]
  rfl

theorem Layout.next (h : Layout P) (hd : g * D P = delta P * d) {n : Nat}
    (r c : Bool) (p : Mask) (ih : Affine (act P (letter c)) (d+2*g) d (intercept P g d c) n) :
    ∃ k : Int,
      d * code false (act P (letter r) (prepend (bit P r c) p)) (n+1) =
      (d+2*g) * code false (prepend (bit P r c) p) (n+1) + intercept P g d r +
        (if r && c then 2*g*err P else 0) + 2^(n+1)*k := by
  obtain ⟨i,hi⟩ := h.increment (left P r c) n p
  obtain ⟨j,hj⟩ := ih (inc P (left P r c) p)
  obtain ⟨k,hk⟩ := h.increment (right P r c) n (act P (letter c) (inc P (left P r c) p))
  refine ⟨(d+2*g)*i + j + d*k,?_⟩
  rw [h.step,code_pre,code_pre,Int.pow_succ]
  have he := residual hd r c
  have hl := h.len r c
  unfold pos at he hl
  grind

theorem Layout.approx (h : Layout P) (hd : g * D P = delta P * d)
    (n : Nat) (hn : (2:Int)^n ∣ 2*g*err P) (r : Bool) :
    Affine (act P (letter r)) (d+2*g) d (intercept P g d r) n := by
  induction n generalizing r with
  | zero => exact fun p => ⟨-intercept P g d r,by simp [code];omega⟩
  | succ n ih =>
    intro p
    obtain ⟨x,q,rfl⟩ := split_input p
    obtain ⟨c,rfl⟩ := h.either r x
    have hn' : (2:Int)^n ∣ 2*g*err P := by
      apply Int.dvd_trans _ hn
      exact ⟨2,Int.pow_succ _ _⟩
    obtain ⟨k,hk⟩ := h.next hd r c q (ih hn' c)
    obtain ⟨l,hl⟩ := hn
    split at hk
    · exact ⟨l+k,by grind⟩
    · exact ⟨k,by simpa using hk⟩

theorem Layout.exact_row (h : Layout P) (hd : g * D P = delta P * d)
    (hz : err P = 0) (r : Bool) (n : Nat) :
    Affine (act P (letter r)) (d+2*g) d (intercept P g d r) n :=
  h.approx hd n (by simp [hz]) r

end ClockSpectra.EqualAffine
