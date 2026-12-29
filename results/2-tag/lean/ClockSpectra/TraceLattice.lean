import ClockSpectra.TraceCounts

/-!
# The opposite-stripe lattice argument by repeated divisibility

Let F be a linear statistic vanishing on the stationary column. If both
sections have the same F, then G on the parent is twice F on a section,
where G is F composed with the transposed incidence matrix. On the
stationary quotient the square of that matrix is the identity. Thus F on
a parent is the sum of G on its children. Iteration forces F to vanish.
-/
namespace ClockSpectra.Trace

abbrev Statistic := Nat → Nat → Nat → Int

theorem dyadic_zero (H : Family) (F G : Statistic)
    (h : ∀ k l m, H k l m → ∃ x y z w t, H x y t ∧ H z w t ∧
      G k l m = 2 * F x y t ∧ F k l m = G x y t + G z w t)
    {k l m : Nat} (hw : H k l m) : F k l m = 0 := by
  have every (n : Nat) : ∀ k l m, H k l m → (2 : Int)^n ∣ F k l m := by
    induction n with
    | zero => simp
    | succ n ih =>
      have aux (i j q : Nat) (hi : H i j q) : (2 : Int)^(n+1) ∣ G i j q := by
        obtain ⟨x,y,z,w,t,hx,_,he,_⟩ := h _ _ _ hi
        rw [he,Int.pow_succ,Int.mul_comm]
        exact Int.mul_dvd_mul_left _ (ih x y t hx)
      intro i j q hi
      obtain ⟨x,y,z,w,t,hx,hz,_,hf⟩ := h _ _ _ hi
      rw [hf]
      exact Int.dvd_add (aux _ _ _ hx) (aux _ _ _ hz)
  apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (every (F k l m).natAbs k l m hw)
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

def splitA : Side := fun k l x y => x+y = k+l
def joinedA : Side := fun _ l x y => x = y+l
def splitB : Side := fun k _ _ y => y = k

variable {H : Family} {u v k l m : Nat}

theorem first_split (h : Steps H 1 2 u v splitA) (hw : H k l m) :
    2*u+v ∣ 3*m := by
  let F : Statistic := fun i j n => 3*(n : Int) - (2*(u : Int)+v)*(i+j)
  let G : Statistic := fun i j n => 3*((n : Int)+(u : Int)*i+(v : Int)*j) -
    (2*(u : Int)+v)*(2*i+2*j)
  have eq : F k l m = 0 := by
    apply dyadic_zero H F G _ hw
    intro i j n hi
    obtain ⟨x,y,z,w,t,hx,hz,ha,hb,he,hf,_⟩ := h _ _ _ hi
    unfold splitA at hf
    have ha' := congrArg Int.ofNat ha
    have hb' := congrArg Int.ofNat hb
    have he' := congrArg Int.ofNat he
    have hf' := congrArg Int.ofNat hf
    refine ⟨x,y,z,w,t,hx,hz,?_,?_⟩ <;> dsimp [F,G] <;> grind
  refine ⟨k+l,?_⟩
  dsimp [F] at eq
  grind

theorem first_joined (h : Steps H 1 2 u v joinedA) (hw : H k l m) :
    2*u+v ∣ m := by
  let F : Statistic := fun i j n => (n : Int) - (2*(u : Int)+v)*(i-j)
  let G : Statistic := fun i j n => (n : Int)+(u : Int)*i+(v : Int)*j -
    (2*(u : Int)+v)*(2*j)
  have eq : F k l m = 0 := by
    apply dyadic_zero H F G _ hw
    intro i j n hi
    obtain ⟨x,y,z,w,t,hx,hz,ha,hb,he,hf,_⟩ := h _ _ _ hi
    unfold joinedA at hf
    have ha' := congrArg Int.ofNat ha
    have hb' := congrArg Int.ofNat hb
    have he' := congrArg Int.ofNat he
    have hf' := congrArg Int.ofNat hf
    refine ⟨x,y,z,w,t,hx,hz,?_,?_⟩ <;> dsimp [F,G] <;> grind
  apply Int.ofNat_dvd.mp
  refine ⟨(k : Int)-l,?_⟩
  dsimp [F] at eq
  grind

theorem second_split (h : Steps H 2 1 u v splitB) (hw : H k l m) :
    u+v ∣ m := by
  let F : Statistic := fun _ j n => (n : Int) - ((u : Int)+v)*j
  let G : Statistic := fun i j n => (n : Int)+(u : Int)*i+(v : Int)*j -
    ((u : Int)+v)*(2*i)
  have eq : F k l m = 0 := by
    apply dyadic_zero H F G _ hw
    intro i j n hi
    obtain ⟨x,y,z,w,t,hx,hz,ha,hb,he,hf,_⟩ := h _ _ _ hi
    unfold splitB at hf
    have ha' := congrArg Int.ofNat ha
    have hb' := congrArg Int.ofNat hb
    have he' := congrArg Int.ofNat he
    have hf' := congrArg Int.ofNat hf
    refine ⟨x,y,z,w,t,hx,hz,?_,?_⟩ <;> dsimp [F,G] <;> grind
  refine ⟨l,?_⟩
  dsimp [F] at eq
  grind

end ClockSpectra.Trace
