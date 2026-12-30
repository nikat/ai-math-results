import NatGame

/-! The diagonal period in every finite band, with the exact lower
threshold. A full width increment r-p carries successes and failures
alike by the slanted period. -/
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {L b p r x y t z a : Int}

/-- A step starts just after difference z. At x=t-1 its first
difference z+1 fails whenever the step is positive. -/
def BandStep (b p r t z : Int) : Prop :=
  0 ≤ t ∧
  (∀ x y, t ≤ x → x ≤ y → y ≤ x+z+(b-2) → shiftEq b (p+r) (p+r) x y) ∧
  (0 < z → 1 ≤ t ∧ ¬shiftEq b (p+r) (p+r) (t-1) (t+z))

theorem initial_step (hl : 3 ≤ L) (e : b=2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Window L) (ha : 0 ≤ a) (hu : a ≤ 2*L-2) :
    BandStep b p r (startX L a) ((b-2)*a) := by
  refine ⟨?_,?_,?_⟩
  · unfold startX tier
    (repeat' split) <;> omega
  · intro x y hx hd hw
    exact first_band hl e ep er w.tests ha hu hx hd (by rw [Int.mul_add,Int.mul_one]; omega)
  · intro h
    have ha' : 1 ≤ a := by
      by_cases zero : a = 0
      · rw [zero,Int.mul_zero] at h; omega
      omega
    exact ⟨by unfold startX tier; (repeat' split) <;> omega, first_failure hl e ep er w ha' hu⟩

theorem carry_iff (period : Periodic b p r) (hq : 0 ≤ p+r)
    (hx : 0 ≤ x) (hd : x+2 ≤ y) :
    shiftEq b (p+r) (p+r) (x+p) (y+r) ↔ shiftEq b (p+r) (p+r) x y := by
  have lo := period.1 x y hx hd
  have hi := period.1 (x+(p+r)) (y+(p+r)) (by omega) (by omega)
  unfold shiftEq at *
  rw [lo,hi,show x+p+(p+r)=x+(p+r)+p by omega,show y+r+(p+r)=y+(p+r)+r by omega]

theorem BandStep.next (h : BandStep b p r t z) (period : Periodic b p r)
    (hp : 0 ≤ p) (hq : 0 ≤ p+r) (hz : 0 < z) : BandStep b p r (t+p) (z+(r-p)) := by
  obtain ⟨ht,good,bad⟩ := h
  refine ⟨by omega,?_,?_⟩
  · intro x y hx hd hw
    by_cases near : y < x+(r-p)+2
    · exact period.2 x y (by omega) hd near
    have a := (carry_iff period hq (by omega : 0 ≤ x-p) (by omega : x-p+2 ≤ y-r)).mpr
      (good (x-p) (y-r) (by omega) (by omega) (by omega))
    simpa only [Int.sub_add_cancel] using a
  · intro _
    obtain ⟨pos,fail⟩ := bad hz
    refine ⟨by omega,?_⟩
    rw [show t+p-1=t-1+p by omega,show t+p+(z+(r-p))=t+z+r by omega]
    exact mt (carry_iff period hq (by omega : 0 ≤ t-1) (by omega : t-1+2 ≤ t+z)).mp fail

theorem band_steps (hl : 3 ≤ L) (e : b=2*L-1) (ep : p=4*b+2) (er : r=b*(2*L)+4)
    (w : Window L) (ha : 0 ≤ a) (hu : a ≤ 2*L-2)
    (n : Nat) (zero : a = 0 → n = 0) :
    BandStep b p r ((n:Int)*p+startX L a) ((b-2)*((n:Int)*(b-1)+a)) := by
  induction n with
  | zero => simpa using initial_step hl e ep er w ha hu
  | succ n ih =>
    have pos : 1 ≤ a := by omega
    have bp := Int.mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ 2*L)
    have nn := Int.mul_nonneg (by omega : 0 ≤ (n:Int)) (by omega : 0 ≤ b-1)
    have hz := Int.mul_pos (by omega : 0 < b-2) (by omega : 0 < (n:Int)*(b-1)+a)
    have tr := (ih (by omega)).next (global_window hl e ep er w.tests) (by omega) (by omega) hz
    have width : r-p = (b-2)*(b-1) := by
      rw [show 2*L=b+1 by omega,Int.mul_add,Int.mul_one] at er
      rw [Int.mul_sub,Int.mul_one,Int.sub_mul]
      omega
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_mul,Int.one_mul,
      show (n:Int)*p+p+startX L a=(n:Int)*p+startX L a+p by omega,
      show (n:Int)*(b-1)+(b-1)+a=(n:Int)*(b-1)+a+(b-1) by omega,
      Int.mul_add (b-2) _ (b-1),←width]
    exact tr

/-- Write k = n·4m + a using 1 ≤ a ≤ 4m for k > 0. At k = 0
both n and a are zero. All subtractions in this definition are natural. -/
def diagonalStart (m D : Nat) :=
  let k := (D-1)/(4*m-1)
  let n := (k-1)/(4*m)
  let a := k-n*(4*m)
  n*(4*(4*m+1)+2) + (2*a+(4*m+3)*(if a=0 then 0 else if a<2*m then 1 else 2))

/-- Increasing a positive cap by W adds one slanted x-displacement
to the sharp threshold. The zero cap is exceptional. -/
theorem diagonalStart_period (m D : Nat) (hm : 1 ≤ m) (hd : 1 ≤ D) :
    diagonalStart m (D+(4*m)*(4*m-1)) = diagonalStart m D + (4*(4*m+1)+2) := by
  let f := fun k : Nat =>
    let n := (k-1)/(4*m)
    let a := k-n*(4*m)
    n*(4*(4*m+1)+2) + (2*a+(4*m+3)*(if a=0 then 0 else if a<2*m then 1 else 2))
  change f ((D+4*m*(4*m-1)-1)/(4*m-1)) = f ((D-1)/(4*m-1)) + _
  rw [show D+4*m*(4*m-1)-1=D-1+4*m*(4*m-1) by omega,
    Nat.add_mul_div_right _ _ (by omega : 0 < 4*m-1)]
  generalize (D-1)/(4*m-1) = k
  by_cases zero : k = 0
  · subst k
    simp only [f,Nat.zero_add, Nat.div_eq_of_lt (by omega : 4*m-1 < 4*m),
      Nat.zero_mul,Nat.sub_zero,Nat.zero_div,Nat.zero_sub,
      if_neg (by omega : ¬4*m = 0),if_neg (by omega : ¬4*m < 2*m),if_true]
    omega
  dsimp only [f]
  rw [show k+4*m-1=k-1+4*m by omega,Nat.add_div_right _ (by omega : 0 < 4*m),
    Nat.succ_mul ((k-1)/(4*m)) (4*(4*m+1)+2),Nat.succ_mul ((k-1)/(4*m)) (4*m),
    show k+4*m-((k-1)/(4*m)*(4*m)+4*m)=k-(k-1)/(4*m)*(4*m) by omega]
  omega

theorem decompose (m D : Nat) (hm : 1 ≤ m) :
    ∃ k n a : Nat, a ≤ 4*m ∧ (a=0 → n=0) ∧ k=n*(4*m)+a ∧
      (4*m-1)*k ≤ D-1 ∧ D ≤ (4*m-1)*k+(4*m-1) ∧
      diagonalStart m D = n*(4*(4*m+1)+2) +
        (2*a+(4*m+3)*(if a=0 then 0 else if a<2*m then 1 else 2)) := by
  let k := (D-1)/(4*m-1)
  let n := (k-1)/(4*m)
  let a := k-n*(4*m)
  have nonneg := Nat.zero_le k
  have d : (4*m-1)*k+(D-1)%(4*m-1)=D-1 := Nat.div_add_mod _ _
  have r := Nat.mod_lt (D-1) (by omega : 0 < 4*m-1)
  have u : n*(4*m)+(k-1)%(4*m)=k-1 := by
    rw [Nat.mul_comm n]; exact Nat.div_add_mod _ _
  have v := Nat.mod_lt (k-1) (by omega : 0 < 4*m)
  refine ⟨k,n,a,by unfold a; omega,?_,by unfold a; omega,by omega,by omega,rfl⟩
  intro h
  unfold a at h
  have hk : k = 0 := by omega
  simp [n,hk]

theorem diagonal_spec (m D : Nat) (hm : 1 ≤ m) (w : Window (2*(m:Int)+1)) :
    let b : Nat := 4*m+1
    let p : Nat := 4*b+2
    let r : Nat := b*(b+1)+4
    ∃ z : Int, BandStep b p r (diagonalStart m D) z ∧
      (0 < diagonalStart m D → 0 < z ∧ z < D) ∧ D ≤ z+((b:Int)-2) := by
  intro b p r
  let L := 2*(m:Int)+1
  have hl : 3 ≤ L := by unfold L; omega
  have e : (b:Int) = 2*L-1 := by unfold b L; omega
  have ep : (p:Int) = 4*(b:Int)+2 := by unfold p; omega
  have er : (r:Int) = (b:Int)*(2*L)+4 := by
    unfold r
    rw [Int.natCast_add,Int.natCast_mul,show ((b+1:Nat):Int)=2*L by omega]
    rfl
  obtain ⟨k,n,a,ha,zero,eq,lo,hi,formula⟩ := decompose m D hm
  have level : tier L a = ((if a=0 then 0 else if a<2*m then 1 else 2 : Nat):Int) := by
    unfold tier L
    (repeat' split) <;> omega
  have start : (diagonalStart m D:Int) = (n:Int)*p+startX L a := by
    rw [formula,startX,level,show 2*L+1=((4*m+3:Nat):Int) by unfold L; omega]
    unfold p b
    simp only [Int.natCast_add,Int.natCast_mul]
    rfl
  have width : (k:Int) = (n:Int)*((b:Int)-1)+a := by
    rw [eq,Int.natCast_add,Int.natCast_mul,show ((4*m:Nat):Int)=(b:Int)-1 by unfold b; omega]
  have z : (((4*m-1)*k:Nat):Int) = ((b:Int)-2)*((n:Int)*((b:Int)-1)+a) := by
    rw [Int.natCast_mul,show ((4*m-1:Nat):Int)=(b:Int)-2 by unfold b; omega,width]
  refine ⟨((4*m-1)*k:Nat),?_,?_,by unfold b; omega⟩
  · rw [z,start]
    exact band_steps hl e ep er w (by omega) (by unfold L; omega)
      n (fun h => zero (by omega))
  · intro ht
    have hk : 0 < k := by
      by_cases h : k = 0
      · have a0 : a = 0 := by omega
        simp [a0,zero a0] at formula
        omega
      omega
    have := Nat.mul_pos (by omega : 0 < 4*m-1) hk
    omega

/-- Full classification for every finite band 0 ≤ y-x ≤ D. -/
theorem diagonal_thresholds_if (hb : Expand game 41) (hw : SmallWindows)
    (m : Nat) (hm : 1 ≤ m) (G : Nat → Nat → Nat) (hg : IsSG (4*m+1) G) (D X₀ : Nat) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let q := p+r
    (∀ x y, X₀ ≤ x → x ≤ y → y ≤ x+D → G (x+q) (y+q) = G x y) ↔ diagonalStart m D ≤ X₀ := by
  intro b p r q
  rw [sg_unique (by omega) hg (sg_isSG (by omega))]
  obtain ⟨z,⟨_,good,fail⟩,positive,cap⟩ :=
    diagonal_spec m D hm (all_windows hb hw _ (by omega) (by omega))
  constructor
  · intro h
    apply Classical.byContradiction
    intro short
    obtain ⟨hp,lt⟩ := positive (by omega)
    have eq := h (diagonalStart m D-1) (diagonalStart m D+z.toNat)
      (by omega) (by omega) (by omega)
    apply (fail hp).2
    unfold grundyNat at eq
    unfold shiftEq
    rw [show ((diagonalStart m D-1+q:Nat):Int)=(diagonalStart m D:Int)-1+((p:Int)+r) by unfold q; omega,
      show ((diagonalStart m D+z.toNat+q:Nat):Int)=(diagonalStart m D:Int)+z+((p:Int)+r) by unfold q; omega,
      show ((diagonalStart m D-1:Nat):Int)=(diagonalStart m D:Int)-1 by omega,
      show ((diagonalStart m D+z.toNat:Nat):Int)=(diagonalStart m D:Int)+z by omega] at eq
    exact eq.symm
  · intro lower x y hx hd hy
    unfold grundyNat q
    simp only [Int.natCast_add]
    exact (good x y (by omega) (by omega) (by omega)).symm

#print axioms diagonal_thresholds_if
end Grundy
