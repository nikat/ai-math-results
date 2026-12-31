import MSSC.PackRepeat

/-! Explicit formula costs for independent factors. -/
namespace MSSC.Pack
variable {X Y Z A B C : Type} {m n : Nat}
  {S : X → Y → Z → Int} {T : A → B → C → Int}

def Formula.both (F : Formula S) (G : Formula T) : Formula (pair S T) where
  Idx := F.Idx × G.Idx
  rows := cross F.rows G.rows
  degree := F.degree+G.degree
  order := F.order+G.order
  left := fun i x q => F.left i.1 x.1 q * G.left i.2 x.2 q
  right := fun i y q => F.right i.1 y.1 q * G.right i.2 y.2 q
  out := fun i z q => F.out i.1 z.1 q * G.out i.2 z.2 q
  dl := fun _ _ => (F.dl ..).mul (G.dl ..)
  dr := fun _ _ => (F.dr ..).mul (G.dr ..)
  dz := fun _ _ => (F.dz ..).mul (G.dz ..)
  exact := by
    intro x y z q hq
    obtain ⟨u,hu⟩ := (F.exact x.1 y.1 z.1).mul (G.exact x.2 y.2 z.2) q hq
    refine ⟨u,Eq.trans ?_ hu⟩
    dsimp only
    rw [← accum_pairs]
    apply accum_congr
    intro i _
    ac_rfl

def Formula.rotate (F : Formula S) : Formula (Pack.rotate S) where
  Idx := F.Idx
  rows := F.rows
  degree := F.degree
  order := F.order
  left := F.right
  right := F.out
  out := F.left
  dl := F.dr
  dr := F.dz
  dz := F.dl
  exact := by
    intro y z x q hq
    obtain ⟨u,hu⟩ := F.exact x y z q hq
    refine ⟨u,Eq.trans ?_ hu⟩
    apply accum_congr
    intro i _
    ac_rfl

def diag (n : Nat) (x y z : Fin n) : Int := if x=y ∧ y=z then 1 else 0
def dot (n : Nat) (_ : Unit) (y z : Fin n) : Int := if y=z then 1 else 0
def dirac (i j : Fin n) : Int := if i=j then 1 else 0

def diagFormula (n : Nat) : Formula (diag n) where
  Idx := Fin n
  rows := List.finRange n
  degree := 0
  order := 0
  left := fun i j _ => dirac i j
  right := fun i j _ => dirac i j
  out := fun i j _ => dirac i j
  dl := fun _ _ => Degree.const _ _
  dr := fun _ _ => Degree.const _ _
  dz := fun _ _ => Degree.const _ _
  exact := by
    intro x y z q _
    refine ⟨0,?_⟩
    simp only [Int.pow_zero,Int.mul_zero,Int.add_zero,Int.one_mul]
    refine Eq.trans (accum_congr ?_) (sum_one _ _ (List.mem_finRange x)
      (List.nodup_finRange n) (fun i => diag n i y z))
    intro i _
    unfold diag dirac
    grind

def dotFormula (n : Nat) : Formula (dot n) where
  Idx := Fin n
  rows := List.finRange n
  degree := 0
  order := 0
  left := fun _ _ _ => 1
  right := fun i j _ => dirac i j
  out := fun i j _ => dirac i j
  dl := fun _ _ => Degree.const _ _
  dr := fun _ _ => Degree.const _ _
  dz := fun _ _ => Degree.const _ _
  exact := by
    intro x y z q _
    refine ⟨0,?_⟩
    simp only [Int.pow_zero,Int.mul_zero,Int.add_zero,Int.one_mul]
    refine Eq.trans (accum_congr ?_) (sum_one _ _ (List.mem_finRange y)
      (List.nodup_finRange n) (fun i => dot n x i z))
    intro i _
    unfold dot dirac
    grind

/-- A finite size bound with the formula itself retained. -/
def Budget (S : X → Y → Z → Int) (m : Nat) := ∃ F : Formula S, F.rows.length ≤ m

namespace Budget

theorem mono (h : Budget S m) (le : m ≤ n) : Budget S n := by
  obtain ⟨F,f⟩ := h
  exact ⟨F,Nat.le_trans f le⟩

theorem step (h : Budget S m) (D : Step S T) : Budget T m := by
  obtain ⟨F,f⟩ := h
  exact ⟨F.via D,f⟩

theorem select (h : Budget S m) (D : Select S T) : Budget T m := h.step D.step

theorem both (h : Budget S m) (g : Budget T n) : Budget (pair S T) (m*n) := by
  obtain ⟨F,f⟩ := h
  obtain ⟨G,g⟩ := g
  exact ⟨F.both G,by simp only [Formula.both,cross_length]; exact Nat.mul_le_mul f g⟩

theorem rot (h : Budget S m) : Budget (rotate S) m := by
  obtain ⟨F,f⟩ := h
  exact ⟨F.rotate,f⟩

theorem powers (h : Budget S m) (n : Nat) : Budget (power S n) (m^n) := by
  obtain ⟨F,f⟩ := h
  exact ⟨F.iterate n,by rw [F.iterate_size]; exact Nat.pow_le_pow_left f _⟩

theorem mult (a b : Nat) : Budget (mulForm a b) (a+b+1) :=
  ⟨mulPlan a b,Nat.le_of_eq (mulPlan_size a b)⟩

theorem diagonal (n : Nat) : Budget (diag n) n :=
  ⟨diagFormula n,Nat.le_of_eq List.length_finRange⟩

theorem dotprod (n : Nat) : Budget (dot n) n :=
  ⟨dotFormula n,Nat.le_of_eq List.length_finRange⟩

theorem framed (h : Budget S m) (q r s t : Nat) :
    Budget (frame q r s t S) (q*(r*(s*(t*m)))) := by
  have g := (diagonal q).both ((dotprod r).both
    ((dotprod s).rot.rot.both ((dotprod t).rot.both h)))
  refine g.select ⟨fun x => (x.1,(),x.2.1,x.2.2.1,x.2.2.2),
    fun y => (y.1,y.2.2.1,(),y.2.1,y.2.2.2),
    fun z => (z.1,z.2.1,z.2.2.1,(),z.2.2.2),?_⟩
  intro x y z
  simp only [pair,diag,dot,rotate,frame]
  grind

end Budget
end MSSC.Pack
