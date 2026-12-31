import MSSC.ProfileRateMetrics

/-! Seven work factors and four space factors for finite integer widths.
All powers have natural exponents. The ratios and normalized scores are
positive reals, so the binary logarithm is additive on these products. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

/-- f is the finite cost and g the corresponding ideal log price. -/
structure Priced (f g : Sample D → ℝ) : Prop where
  pos : ∀ s, 0 < f s
  near : Near (fun s => lg (f s)) g

namespace Priced

variable {f g u v : Sample D → ℝ}

theorem mul (h : Priced f g) (k : Priced u v) :
    Priced (fun s => f s * u s) (fun s => g s + v s) :=
  ⟨fun s => mul_pos (h.pos s) (k.pos s),
    (Near.same fun s => lg_mul (h.pos s) (k.pos s)).trans (h.near.add k.near)⟩

theorem bits {x : Sample D → ℕ} (h : Near (fun s => (x s:ℝ)) g) :
    Priced (fun s => 2^(x s)) g :=
  ⟨fun _ => by positivity,(Near.same fun s => lg_pow (x s)).trans h⟩

theorem base {x : Sample D → ℕ} (h : Near (fun s => (x s:ℝ)) g)
    {a : ℝ} (p : 0 < a) :
    Priced (fun s => a^(x s)) (fun s => g s * lg a) :=
  ⟨fun _ => by positivity,(Near.same fun s => lg_pow_real a (x s)).trans (h.mul _)⟩

theorem repeated (p : ∀ s, 0 < f s) (h : Near (fun s => s.b*lg (f s)) g) :
    Priced (fun s => (f s)^(s.b)) g :=
  ⟨fun s => pow_pos (p s) _,(Near.same fun s => lg_pow_real _ s.b).trans h⟩

theorem count {x : Sample D → ℕ} (h : ∀ s, 0 < x s) (e : Near (fun s => lg (x s)) g) :
    Priced (fun s => (x s:ℝ)) g :=
  ⟨fun s => Nat.cast_pos.mpr (h s),e⟩

end Priced

namespace Sample

variable (s : Sample D)

def taskCount := s.A * s.Q^s.b
def work1 : ℝ := s.A * s.B * 2^(s.b*s.phi+s.d) * s.K * 2^s.loose
def work2 : ℝ := s.taskCount * s.M * s.localM^s.b * s.S * 2^s.t
def work3 : ℝ := s.taskCount * s.R * ((s.left:ℝ)/2^s.r)^s.b * s.S * s.K * 2^s.t
def work4 : ℝ := s.A * s.B * 2^(s.a+s.n-s.m)
def work5 : ℝ := s.taskCount * (5/2)^s.mp * 2^s.d * (s.right:ℝ)^s.b * 2^s.t
def work6 : ℝ := s.taskCount * s.C
def work7 : ℝ := s.taskCount * 2^(s.n+s.k0)
def space1 : ℝ := (s.C:ℝ) * s.Q^s.b
def space2 : ℝ := 2^(s.b*s.phi+s.d+s.k0)
def space3 : ℝ := 3^s.mp
def space4 : ℝ := 2^(s.n+s.k0)

theorem cost_A : Priced (D:=D) A (fun s => s.p.task (recipe D)) := ⟨A_pos,near_A⟩
theorem cost_Q : Priced (D:=D) (fun s => s.Q^s.b) (fun s => s.p.l*(recipe D).Q.val) :=
  Priced.repeated Q_pos near_Q
theorem cost_task : Priced (D:=D) taskCount (fun s => s.p.splitCost (recipe D)) :=
  cost_A.mul cost_Q

theorem cost_B : Priced (D:=D) (fun s => s.B) (fun s => s.p.b0) :=
  Priced.count B_pos near_B
theorem cost_S : Priced (D:=D) (fun s => s.S) (fun s => s.p.s0) :=
  Priced.count S_pos near_S
theorem cost_K : Priced (D:=D) (fun s => s.K) (fun s => s.p.K (recipe D)) :=
  Priced.count K_pos near_K
theorem cost_C : Priced (D:=D) (fun s => s.C) (fun s => s.p.cells (recipe D)) :=
  Priced.count C_pos near_C

theorem cost_M : Priced (D:=D) M (fun s => s.p.m0) := ⟨M_pos,near_M⟩
theorem cost_R : Priced (D:=D) R (fun s => s.p.ell s.U s.V) := ⟨R_pos,near_R⟩
theorem cost_localM : Priced (D:=D) (fun s => s.localM^s.b) (fun s => s.p.l*(recipe D).M1.val) :=
  Priced.repeated localM_pos near_localM
theorem cost_right : Priced (D:=D) (fun s => (s.right:ℝ)^s.b) (fun s => s.p.l*(recipe D).HX.val) :=
  Priced.repeated (f:=fun s => (s.right:ℝ)) (fun s => Nat.cast_pos.mpr s.right_pos) near_right
theorem cost_left : Priced (D:=D) (fun s => ((s.left:ℝ)/2^s.r)^s.b)
    (fun s => s.p.l*((recipe D).HZ.val-(recipe D).r)) := by
  apply Priced.repeated (f:=fun s => (s.left:ℝ)/2^s.r)
  · intro s; have := s.left_pos; positivity
  refine (Near.same fun s => ?_).trans near_left_discount
  have := s.left_pos
  rw [lg_div (by positivity) (by positivity),lg_pow]

theorem near_block : Near (D:=D) (fun s => (↑(s.b*s.phi+s.d):ℝ))
    (fun s => s.p.l*(recipe D).phi+s.p.d) := by
  refine (Near.same fun s => ?_).trans ((near_count (recipe D).phi).add near_d)
  rw [Nat.cast_add,Nat.cast_mul]; rfl

theorem near_last : Near (D:=D) (fun s => (↑(s.n+s.k0):ℝ))
    (fun s => s.p.n+s.p.k0 (recipe D)) :=
  (Near.same fun _ => Nat.cast_add _ _).trans (near_n.add near_k0)

theorem near_storage : Near (D:=D) (fun s => (↑(s.b*s.phi+s.d+s.k0):ℝ))
    (fun s => s.p.l*(recipe D).phi+s.p.d+s.p.k0 (recipe D)) :=
  (Near.same fun _ => Nat.cast_add _ _).trans (near_block.add near_k0)

theorem cost_t : Priced (D:=D) (fun s => 2^s.t) (fun s => s.p.t) :=
  Priced.bits (x:=t) near_t

end Sample

end
end MSSC.Edition2.Profile
