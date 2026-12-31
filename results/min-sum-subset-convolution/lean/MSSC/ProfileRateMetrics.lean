import MSSC.ProfileRateLeft

/-! Link every weighted charge to the actual prefix or local metric
used by the address program. -/
namespace MSSC.Edition2.Profile
noncomputable section
open Mass
variable {D : Design}

open MSSC.Edition2.Binary

namespace Sample
variable (s : Sample D)

def outerZone := prefixZone D s.hd s.N s.i s.l s.j
def localZone := letterZone D s.hd s.N
def M := meanCost s.outerZone.M
def R := meanCost s.outerZone.L
def localM := meanCost s.localZone.M
def localR := meanCost s.localZone.L

theorem M_pos : 0 < s.M := mean_pos _
theorem R_pos : 0 < s.R := mean_pos _
theorem localM_pos : 0 < s.localM := mean_pos _
theorem localR_pos : 0 < s.localR := mean_pos _

theorem M_log : lg s.M = s.q.m0 := donor_log s.outerZone

theorem R_log : lg s.R = s.q.ell s.U s.V := by
  rw [R,left_log _ rfl]
  change (s.m:ℝ) * (maskBase s.U s.V).val -
      s.q.A * lg ((s.U:ℝ)/scale) - s.q.C * lg ((s.V:ℝ)/scale) = _
  rw [s.m_eq]; rfl

theorem K_log : lg (meanCost s.outerZone.K) = s.q.b0 - s.q.a :=
  kernel_log s.outerZone

theorem localM_log : lg s.localM = s.N*(recipe D).M1.val := by
  rw [localM,donor_log]
  simp only [localZone,letterZone,Nat.cast_mul,← mul_add,H_scale,Recipe.M1,Recipe.D1,Recipe.HZ,
    Formula.val_add,Formula.val_sub,Formula.val_ent,Formula.val_int,Nat.cast_add]
  have hc (u v : ℝ) : H ((s.N:ℝ)*u) (s.N*v) 0 = s.N*H u v 0 := by
    simpa only [mul_zero] using H_scale (s.N:ℝ) u v 0
  rw [hc,Nat.cast_zero]
  ring

theorem localR_log : lg s.localR = s.N*(recipe D).L1.val := by
  rw [localR,left_log _ rfl]
  simp only [localZone,letterZone,Zone.n,Recipe.L1,mask,Nat.cast_mul,Nat.cast_add,
    Formula.val_mul,Formula.val_log,Formula.val_sub]
  ring

theorem near_M : Near (D:=D) (fun s => lg s.M) (fun s => s.p.m0) :=
  (Near.same M_log).trans near_m0
theorem near_R : Near (D:=D) (fun s => lg s.R) (fun s => s.p.ell s.U s.V) :=
  (Near.same R_log).trans near_ell
theorem near_localM : Near (D:=D) (fun s => s.b*lg s.localM)
    (fun s => s.p.l*(recipe D).M1.val) := by
  refine (Near.same fun s => ?_).trans (nearl.mul _)
  rw [s.ql,s.localM_log,mul_assoc]

theorem near_left_discount : Near (D:=D) (fun s => s.b*(lg s.left-s.r))
    (fun s => s.p.l*((recipe D).HZ.val-(recipe D).r)) := by
  refine (Near.same fun s => ?_).trans ((near_left.sub (near_count (recipe D).r)).trans
    (Near.same fun s => ?_))
  · rw [mul_sub]; rfl
  · rw [mul_sub]

end Sample

end
end MSSC.Edition2.Profile
