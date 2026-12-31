import MSSC.ProfileRateCounts

/-! The logarithms of the exact finite factors, including the two
covering ratios, before multiplication by the RAM overhead. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

namespace Sample

variable (s : Sample D)

def pop := triples s.i s.j s.l
def pre := triples s.I s.J s.Z
def suf := triples s.X s.Y s.W
def z1 := s.N*(recipe D).z1
def z2 := s.N*(recipe D).z2
def z3 := s.N*(recipe D).z3
def x1 := s.N*(recipe D).x1
def x2 := s.N*(recipe D).x2
def h1 := s.N*(recipe D).h1
def h2 := s.N*(recipe D).h2
def letter := triples s.h1 s.h2 s.z3
def left := triples s.z1 s.z2 s.z3
def right := subsets s.x1 s.x2
def B := subsets s.J (s.I+s.Z)
def S := subsets (s.X+s.Y) s.W
def K := subsets s.X s.Y * s.right ^ s.b
def C := s.pre * s.left ^ s.b * s.S
def A : ℝ := s.pop / ((s.pre:ℝ) * s.suf * s.letter ^ s.b)
def Q : ℝ := s.letter / ((s.left:ℝ) * s.right)

theorem pop_pos : 0 < s.pop := triples_pos ..
theorem pre_pos : 0 < s.pre := triples_pos ..
theorem suf_pos : 0 < s.suf := triples_pos ..
theorem letter_pos : 0 < s.letter := triples_pos ..
theorem left_pos : 0 < s.left := triples_pos ..
theorem right_pos : 0 < s.right := subsets_pos ..
theorem B_pos : 0 < s.B := subsets_pos ..
theorem S_pos : 0 < s.S := subsets_pos ..
theorem K_pos : 0 < s.K := Nat.mul_pos (subsets_pos ..) (Nat.pow_pos s.right_pos)
theorem C_pos : 0 < s.C :=
  Nat.mul_pos (Nat.mul_pos s.pre_pos (Nat.pow_pos s.left_pos)) s.S_pos

theorem A_pos : 0 < s.A := by
  have := s.pop_pos
  have := s.pre_pos
  have := s.suf_pos
  have := s.letter_pos
  unfold A
  positivity

theorem Q_pos : 0 < s.Q := by
  have := s.letter_pos
  have := s.left_pos
  have := s.right_pos
  unfold Q
  positivity

theorem near_pop : Near (D:=D) (fun s => lg s.pop) (fun s => s.p.hp (recipe D)) := by
  refine (near_triples (x:=Sample.i) (y:=Sample.j) (z:=Sample.l)
    (D:=D) (by intro s; unfold n; omega)).trans (Near.same fun s => ?_)
  rw [hp,s.ref.one,s.ref.two,s.ref.three]

theorem near_pre : Near (D:=D) (fun s => lg s.pre) (fun s => s.p.hg) :=
  (near_triples (x:=I) (y:=J) (z:=Z) (by intro s; have := s.counts; omega)).trans near_hg

theorem near_suf : Near (D:=D) (fun s => lg s.suf) (fun s => s.p.hy) :=
  (near_triples (x:=X) (y:=Y) (z:=W) (by intro s; have := s.counts; omega)).trans near_hy

theorem near_B : Near (D:=D) (fun s => lg s.B) (fun s => s.p.b0) := by
  refine (near_subsets (x:=J) (y:=fun s => s.I+s.Z)
    (by intro s; have := s.counts; omega)).trans ((Near.same fun s => ?_).trans near_b0)
  rw [Nat.cast_add]; rfl

theorem near_S : Near (D:=D) (fun s => lg s.S) (fun s => s.p.s0) := by
  refine (near_subsets (x:=fun s => s.X+s.Y) (y:=W)
    (by intro s; have := s.counts; omega)).trans ((Near.same fun s => ?_).trans near_s0)
  rw [Nat.cast_add]; rfl

private theorem total_le (D : Design) (h : D ∈ designs) : (recipe D).sumH ≤ scale := by
  have q := (all_profiles h (show 0 ≤ (0:ℕ) from le_rfl) le_rfl).1.1
  unfold Recipe.shape at q
  exact q.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.le

private theorem repeat_all {a b c : ℕ} (h : D ∈ designs → a+b+c ≤ scale) :
    Near (D:=D) (fun s => s.b*lg (triples (s.N*a) (s.N*b) (s.N*c)))
      (fun s => s.p.l*(Formula.ent a b c).val) := by
  by_cases e : D ∈ designs
  · exact near_repeated (h e)
  exact Near.same fun s => (e s.hd).elim

theorem near_letter : Near (D:=D) (fun s => s.b*lg s.letter)
    (fun s => s.p.l*(recipe D).HH.val) := by
  apply repeat_all
  intro h
  have t := total_le D h
  unfold Recipe.sumH Recipe.sumZ Recipe.sumX at t
  unfold Recipe.h1 Recipe.h2
  omega

theorem near_left : Near (D:=D) (fun s => s.b*lg s.left)
    (fun s => s.p.l*(recipe D).HZ.val) := by
  apply repeat_all
  intro h
  exact le_trans (Nat.le_add_right ..) (total_le D h)

theorem near_right : Near (D:=D) (fun s => s.b*lg s.right)
    (fun s => s.p.l*(recipe D).HX.val) := by
  refine (Near.same ?_).trans (repeat_all (a:=(recipe D).x1) (b:=(recipe D).x2) (c:=0) ?_)
  · intro s
    simp only [right,x1,x2,mul_zero,triples_zero]
  · intro h
    rw [add_zero]
    exact le_trans (Nat.le_add_left ..) (total_le D h)

theorem near_K : Near (D:=D) (fun s => lg s.K) (fun s => s.p.K (recipe D)) := by
  have t := (near_subsets (D:=D) (x:=X) (y:=Y)
    (by intro s; have := s.counts; omega)).trans near_xy
  refine (Near.same fun s => ?_).trans (t.add near_right)
  rw [K,lg_product (subsets_pos ..) (Nat.pow_pos s.right_pos),lg_power]

theorem near_C : Near (D:=D) (fun s => lg s.C) (fun s => s.p.cells (recipe D)) := by
  refine (Near.same fun s => ?_).trans ((near_pre.add near_left).add near_S)
  rw [C,lg_product (Nat.mul_pos s.pre_pos (Nat.pow_pos s.left_pos)) s.S_pos,
    lg_product s.pre_pos (Nat.pow_pos s.left_pos),lg_power]

theorem near_A : Near (D:=D) (fun s => lg s.A) (fun s => s.p.task (recipe D)) := by
  refine (Near.same fun s => ?_).trans (((near_pop.sub near_pre).sub near_suf).sub near_letter)
  have a : (0:ℝ) < s.pop := by exact_mod_cast s.pop_pos
  have b : (0:ℝ) < s.pre := by exact_mod_cast s.pre_pos
  have c : (0:ℝ) < s.suf := by exact_mod_cast s.suf_pos
  have d : (0:ℝ) < s.letter := by exact_mod_cast s.letter_pos
  rw [A,lg_div a (by positivity),lg_mul (mul_pos b c) (by positivity),
    lg_mul b c,← Nat.cast_pow,lg_power]
  ring

theorem near_Q : Near (D:=D) (fun s => s.b*lg s.Q)
    (fun s => s.p.l*(recipe D).Q.val) := by
  refine (Near.same fun s => ?_).trans
    (((near_letter.sub near_left).sub near_right).trans (Near.same fun s => ?_))
  · have a : (0:ℝ) < s.letter := by exact_mod_cast s.letter_pos
    have b : (0:ℝ) < s.left := by exact_mod_cast s.left_pos
    have c : (0:ℝ) < s.right := by exact_mod_cast s.right_pos
    rw [Q,lg_div a (mul_pos b c),lg_mul b c]; ring
  · rw [Recipe.Q,Formula.val_sub,Formula.val_sub,mul_sub,mul_sub]

theorem near_split : Near (D:=D) (fun s => lg s.A + s.b*lg s.Q)
    (fun s => s.p.splitCost (recipe D)) := near_A.add near_Q

end Sample

end
end MSSC.Edition2.Profile
