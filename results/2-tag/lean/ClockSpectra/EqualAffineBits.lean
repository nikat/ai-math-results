import ClockSpectra.EqualAffineGray

/-! Two consecutive bits suffice for the sibling identity. The input
difference changes sign at each source. Coding the first two active
source labels uses the same odd slope in both rows. -/
namespace ClockSpectra.EqualAffine
open Same Opposite AffineThree

def bits (x y : Bool) : Int := x.toNat + 2*(y.toNat:Int)
def rise (P : Rules) (i : L) (x y : Bool) := out P (sec P [i] x) y

variable {P : Rules} {n : Nat}

theorem low (x y : Bool) (p : Mask) :
    code false (prepend x (prepend y p)) 2 = bits x y := by
  rw [code_pre,code_pre,code];simp [bits]

theorem sec_cat (P : Rules) (u v : W) (x : Bool) :
    sec P (u++v) x = sec P u x ++ sec P v (out P u x) := by
  unfold sec child out
  rw [List.flatMap_append,Trace.stripe_append]
  cases x <;> cases h : parity (u.flatMap P) <;> rfl

theorem out_single (P : Rules) (i : L) (x : Bool) :
    out P [i] x = (x ^^ parity (P i)) := by simp [out]

theorem low_step (P : Rules) (i : L) (x y : Bool) :
    code false (act P i (prepend x (prepend y zero))) 2 =
      bits (out P [i] x) (rise P i x y) := by
  rw [act,op_step,op_step,low,out_single,Bool.true_xor,sweep_stripe]
  simp [rise,out,sec,child]

theorem Layout.move_copy (h : Layout P) (x y : Bool) :
    (bits (out P [0] x) (rise P 0 x y) - bits x y)%4 = 1 := by
  cases x <;> cases y <;> simp [bits,rise,out,sec,child,h.copy,stripe] <;> decide

theorem Level.move_source (h : Level P n) (r x y : Bool) :
    (bits (out P [letter r] x) (rise P (letter r) x y) + bits x y)%4 =
      (D P * intercept P (delta P) (D P) r)%4 := by
  have hd : (2:Int)^2 ∣ 2*delta P*err P := by
    obtain ⟨k,hk⟩ := h.error
    rw [hk,half_four]
    exact ⟨2^n*(1+2*k),by rw [Int.mul_assoc];rfl⟩
  obtain ⟨k,hk⟩ := h.approx (g := delta P) (d := D P) rfl 2 hd r
    (prepend x (prepend y zero))
  rw [low_step,low] at hk
  let a := bits (out P [letter r] x) (rise P (letter r) x y)
  let b := bits x y
  let c := intercept P (delta P) (D P) r
  have hv : D P*a = (D P+2*delta P)*b+c+4*k := hk
  have he : (D P + delta P) = 2*((D P + delta P)/2) := by
    have := h.diff;have := h.den;omega
  have hh : D P = 1+2*(D P / 2) := by have := h.den;omega
  have hu : D P*D P = 1+4*((D P/2)*(D P/2+1)) := by grind
  have hm : a+b-D P*c =
      4*(D P*((D P+delta P)/2*b+k) - (D P/2)*(D P/2+1)*(a+b)) := by grind
  change (a+b)%4 = (D P*c)%4
  omega

def further (P : Rules) (r x y : Bool) :=
  let c := pick P r x
  pick P c (out P (List.replicate (left P r c) 0) y)

theorem Layout.rep_parity (h : Layout P) (i : Nat) (y : Bool) :
    ((out P (List.replicate i 0) y).toNat : Int) % 2 = (y.toNat+(i:Int))%2 := by
  have he : (List.replicate i 0).flatMap P = List.replicate i 0 := by
    induction i with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ,h.copy,ih]
  unfold out parity
  rw [he,List.length_replicate]
  by_cases hi : i % 2 = 1 <;> cases y <;> simp [hi] <;> omega

theorem Layout.local_bits (h : Layout P) (he : err P%4 = 0) (r x y : Bool) :
    (bits x y + D P * bits (pick P r x) (further P r x y)) % 4 =
      (-pos P r false - 2*pos P false false)%4 := by
  let c := pick P r x
  let l := left P r c
  let z := out P (List.replicate l 0) y
  let v := pick P c z
  have hc : pos P r c = 2*(l:Int)-x.toNat := by
    unfold c l pos; rw [h.active]
  have hv : pos P c v = 2*(left P c v:Int)-z.toNat := by
    rw [pos,h.active]
  have hz : ((z.toNat:Int))%2 = (y.toNat+(l:Int))%2 := h.rep_parity l y
  have hh : (bits x y + pos P r c + 2*pos P c v)%4 = 0 := by
    unfold bits;omega
  have ha := h.odd_gap false
  have hb := h.odd_gap true
  change (bits x y + D P * bits c v) % 4 = _
  clear hc hv hz
  unfold D err gap at *
  revert hh
  cases r <;> cases c <;> cases v <;> simp [bits] <;> omega

end ClockSpectra.EqualAffine
