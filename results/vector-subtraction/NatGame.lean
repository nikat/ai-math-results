import Core

/-! Natural-coordinate formulation. The predicates below specialize the interface
of ThreeMove.Move and ThreeMove.IsSG (Chakrawar, ThreeDefs.lean) to a=2.
They are stated locally to avoid requiring Mathlib or GameProof. -/
namespace Grundy
set_option autoImplicit false
set_option maxHeartbeats 1500000

def Move (b x y u v : Nat) : Prop :=
  (2 ≤ x ∧ b ≤ y ∧ u = x-2 ∧ v = y-b) ∨
  (b ≤ x ∧ 2 ≤ y ∧ u = x-b ∧ v = y-2) ∨
  (2+b ≤ x ∧ 2+b ≤ y ∧ u = x-(2+b) ∧ v = y-(2+b))

def IsSG (b : Nat) (G : Nat → Nat → Nat) : Prop :=
  ∀ x y, (∀ u v, Move b x y u v → G u v ≠ G x y) ∧
    (∀ w, w < G x y → ∃ u v, Move b x y u v ∧ G u v = w)

def grundyNat (b x y : Nat) : Nat := sg b x y

variable {b : Nat} {G H : Nat → Nat → Nat}

theorem legal_target {x y a d w : Nat}
    (hw : w < 4) (h : w = sg b ((x : Int)-a) ((y : Int)-d)) :
    a ≤ x ∧ d ≤ y ∧ grundyNat b (x-a) (y-d) = w := by
  have ok : a ≤ x ∧ d ≤ y := by
    by_cases z : a ≤ x ∧ d ≤ y
    · exact z
    rw [sg.eq_1, if_pos (by omega)] at h
    omega
  refine ⟨ok.1,ok.2,?_⟩
  unfold grundyNat
  rw [Int.ofNat_sub ok.1,Int.ofNat_sub ok.2]
  exact h.symm

theorem sg_isSG (hb : 0 < b) : IsSG b (grundyNat b) := by
  intro x y
  have rule : grundyNat b x y =
      mex (sg b ((x:Int)-2) ((y:Int)-b)) (sg b ((x:Int)-b) ((y:Int)-2))
        (sg b ((x:Int)-↑(2+b : Nat)) ((y:Int)-↑(2+b : Nat))) := by
    unfold grundyNat
    rw [sg.eq_1, if_neg (by omega), show ((2+b : Nat):Int)=(b:Int)+2 by omega]
  rw [rule]
  obtain ⟨bound,a,d,f,small⟩ := mex_spec (sg b ((x:Int)-2) ((y:Int)-b))
    (sg b ((x:Int)-b) ((y:Int)-2)) (sg b ((x:Int)-↑(2+b : Nat)) ((y:Int)-↑(2+b : Nat)))
  constructor
  · intro u v m
    unfold grundyNat
    rcases m with ⟨i,j,rfl,rfl⟩|⟨i,j,rfl,rfl⟩|⟨i,j,rfl,rfl⟩ <;>
      rw [Int.ofNat_sub i,Int.ofNat_sub j]
    · exact Ne.symm a
    · exact Ne.symm d
    · exact Ne.symm f
  · intro w hw
    have lt := Nat.lt_trans hw bound
    rcases small w hw with a'|d'|f'
    · obtain ⟨i,j,t⟩ := legal_target (a:=2) lt a'
      exact ⟨_,_,.inl ⟨i,j,rfl,rfl⟩,t⟩
    · obtain ⟨i,j,t⟩ := legal_target (d:=2) lt d'
      exact ⟨_,_,.inr (.inl ⟨i,j,rfl,rfl⟩),t⟩
    · obtain ⟨i,j,t⟩ := legal_target lt f'
      exact ⟨_,_,.inr (.inr ⟨i,j,rfl,rfl⟩),t⟩

theorem sg_unique (hb : 0 < b) (hg : IsSG b G) (hh : IsSG b H) : G = H := by
  funext x
  induction x using Nat.strongRecOn with
  | ind x ih =>
    funext y
    have agree : ∀ u v, Move b x y u v → G u v = H u v := by
      intro u v m
      unfold Move at m
      exact congrFun (ih u (by omega)) v
    rcases Nat.lt_trichotomy (G x y) (H x y) with lt|eq|gt
    · obtain ⟨u,v,m,t⟩ := (hh x y).2 _ lt
      exact False.elim ((hg x y).1 u v m ((agree u v m).trans t))
    · exact eq
    · obtain ⟨u,v,m,t⟩ := (hg x y).2 _ gt
      exact False.elim ((hh x y).1 u v m ((agree u v m).symm.trans t))


theorem nat_periods {p r : Nat} (hb : 0 < b) (hpr : p ≤ r)
    (period : Periodic b p r) (hg : IsSG b G) :
    (∀ x y, x+2 ≤ y → G (x+p) (y+r) = G x y) ∧
    (∀ x y, p ≤ x → x ≤ y → y < x+(r-p)+2 →
      G (x+(p+r)) (y+(p+r)) = G x y) := by
  rw [sg_unique hb hg (sg_isSG hb)]
  unfold grundyNat
  constructor
  · intro x y hy
    simp only [Int.natCast_add]
    exact (period.1 x y (by omega) (by omega)).symm
  · intro x y hx hy hd
    simp only [Int.natCast_add]
    exact (period.2 x y (by omega) (by omega) (by omega)).symm

theorem periodicity_nat_if (hc : Expand game 49) (hw : SmallWindows)
    (m : Nat) (hm : 1 ≤ m) (G : Nat → Nat → Nat) (hg : IsSG (4*m+1) G) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let q := p+r
    (∀ x y, x+2 ≤ y → G (x+p) (y+r) = G x y) ∧
    (∀ x y, p ≤ x → x ≤ y → y < x+(r-p)+2 → G (x+q) (y+q) = G x y) := by
  let b := 4*m+1
  have hpr : 4*b+2 ≤ b*(b+1)+4 := by
    have h := Nat.mul_le_mul_left b (show 4 ≤ b+1 by unfold b; omega)
    omega
  apply nat_periods (by omega : 0 < 4*m+1) hpr _ hg
  simp only [b,Int.natCast_add,Int.natCast_mul]
  exact periodicity_if hc hw m (by omega)

theorem sharpness_nat_if (hc : Expand game 49) (hw : SmallSharp)
    (m : Nat) (hm : 1 ≤ m) (G : Nat → Nat → Nat) (hg : IsSG (4*m+1) G) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let q := p+r
    let z := (b+2)*(2*m+1)+b-1
    G z (z+1) = 1 ∧ G (z+p) (z+1+r) = 3 ∧
    G (p-1) r = 2 ∧ G (p-1+q) (r+q) = 3 := by
  have hb : 0 < 4*m+1 := by omega
  rw [sg_unique hb hg (sg_isSG hb)]
  dsimp only [grundyNat]
  simp only [Int.ofNat_sub (show 1 ≤ (4*m+1+2)*(2*m+1)+(4*m+1) by omega),
    Int.ofNat_sub (show 1 ≤ 4*(4*m+1)+2 by omega), Int.natCast_add,Int.natCast_mul]
  exact sharpness_if hc hw m (by omega)

/-- Necessary and sufficient lower bounds for the specified shifts.
In the second equivalence the band width is kept fixed at r-p+2. -/
theorem thresholds_if (hc : Expand game 49) (hw : SmallWindows)
    (hs : SmallSharp)
    (m : Nat) (hm : 1 ≤ m) (G : Nat → Nat → Nat) (hg : IsSG (4*m+1) G) (D X₀ : Nat) :
    let b := 4*m+1
    let p := 4*b+2
    let r := b*(b+1)+4
    let q := p+r
    ((∀ x y, x+D ≤ y → G (x+p) (y+r) = G x y) ↔ 2 ≤ D) ∧
    ((∀ x y, X₀ ≤ x → x ≤ y → y < x+(r-p)+2 → G (x+q) (y+q) = G x y) ↔ p ≤ X₀) := by
  let b := 4*m+1
  let p := 4*b+2
  let r := b*(b+1)+4
  let z := (b+2)*(2*m+1)+b-1
  have hpr : p ≤ r := by
    have h := Nat.mul_le_mul_left b (show 4 ≤ b+1 by unfold b; omega)
    unfold p r
    omega
  have hp : 0 < p := by unfold p; omega
  obtain ⟨a,d⟩ := periodicity_nat_if hc hw m hm G hg
  obtain ⟨a₁,a₂,d₁,d₂⟩ := sharpness_nat_if hc hs m hm G hg
  constructor
  · constructor
    · intro h
      apply Classical.byContradiction
      intro bad
      have fail := h z (z+1) (by omega)
      exact absurd (a₂.symm.trans (fail.trans a₁)) (by decide)
    · exact fun h x y hy => a x y (by omega)
  · constructor
    · intro h
      change p ≤ X₀
      apply Classical.byContradiction
      intro bad
      have fail := h (p-1) r (by omega) (by omega) (by change r < p-1+(r-p)+2; omega)
      exact absurd (d₂.symm.trans (fail.trans d₁)) (by decide)
    · exact fun h x y hx hy hd => d x y (Nat.le_trans h hx) hy hd

#print axioms thresholds_if
#print axioms periodicity_nat_if
#print axioms sharpness_nat_if
end Grundy
