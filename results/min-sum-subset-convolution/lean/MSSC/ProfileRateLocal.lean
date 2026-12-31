import MSSC.ProfileRateCone

/-! Local Walsh parameters. Counts and rates in the local formulae
are scaled by 10^12. Every logarithm is of an explicit rational. -/

namespace MSSC.Edition2.Profile
open Formula

def maskBase (a b : ℕ) :=
  log (2*scale*scale + a*scale + b*scale + a*b) (2*scale*scale)

def mask (i j k a b : ℕ) :=
  mul (i+j+k) (maskBase a b) - mul i (log a scale) - mul k (log b scale)

namespace Recipe

def h1 (d : Recipe) := d.z1 + d.x1
def h2 (d : Recipe) := d.z2 + d.x2
def sumZ (d : Recipe) := d.z1 + d.z2 + d.z3
def sumX (d : Recipe) := d.x1 + d.x2
def sumH (d : Recipe) := d.sumZ + d.sumX
def HZ (d : Recipe) := ent d.z1 d.z2 d.z3
def HX (d : Recipe) := ent d.x1 d.x2 0
def HH (d : Recipe) := ent d.h1 d.h2 d.z3
def Q (d : Recipe) := d.HH - d.HZ - d.HX
def D1 (d : Recipe) := ent d.z2 (d.z1+d.z3) 0 + int (d.z1+d.z3)
def M1 (d : Recipe) := d.HZ + d.HZ - d.D1
def L1 (d : Recipe) := mask d.z1 d.z2 d.z3 d.localA d.localB
def firstRow (d : Recipe) := ent d.h1 (d.h2+d.z3) 0

def shape (d : Recipe) : Prop :=
  0 < d.z1 ∧ 0 < d.z2 ∧ 0 < d.z3 ∧ 0 < d.x1 ∧ 0 < d.x2 ∧
  0 < d.W ∧ 0 < d.r ∧ 0 < d.omega ∧ 0 < d.xi ∧
  0 < d.localA ∧ 0 < d.localB ∧ 0 < d.nearA ∧ 0 < d.nearB ∧
  d.r < d.sumZ ∧ d.sumH < scale ∧ d.sumH < d.phi ∧
  (d.W*d.omega + d.omega*d.xi + d.xi*d.W)^2 <
    4*d.W*d.omega*d.xi*(d.phi-d.r) ∧
  d.r + max (d.W+d.omega) (max (d.omega+d.xi) (d.xi+d.W)) < d.phi

instance (d : Recipe) : Decidable (shape d) := by unfold shape; infer_instance

def strict (x y : Formula) : Prop := bound true x < bound false y

instance (x y : Formula) : Decidable (strict x y) := by unfold strict; infer_instance

def testLocal (d : Recipe) : Prop :=
  d.shape ∧ strict (int 0) d.Q ∧ strict d.L1 (d.HZ - int d.r) ∧
  strict (d.HZ - int d.r) d.M1 ∧ strict (d.D1+d.Q) (int (d.r + d.omega)) ∧
  strict d.firstRow (int d.xi)

instance (d : Recipe) : Decidable (testLocal d) := by unfold testLocal; infer_instance

def localBounds (d : Recipe) : Prop :=
  d.shape ∧ 0 < d.Q.val ∧ d.L1.val < d.HZ.val - d.r ∧
  d.HZ.val - d.r < d.M1.val ∧ (d.D1.val + d.Q.val) < (d.r:ℝ) + d.omega ∧
  d.firstRow.val < d.xi

theorem localBounds_of_test {d : Recipe} (h : d.testLocal) : d.localBounds := by
  rcases h with ⟨sh,hq,hl,hm,hd,hf⟩
  refine ⟨sh,?_,?_,?_,?_,?_⟩
  · simpa only [val_int,Nat.cast_zero] using Formula.lt (x:=int 0) (y:=d.Q) hq
  · simpa only [val_sub,val_int] using Formula.lt (x:=d.L1) (y:=d.HZ - int d.r) hl
  · simpa only [val_sub,val_int] using Formula.lt (x:=d.HZ - int d.r) (y:=d.M1) hm
  · simpa only [val_add,val_int,Nat.cast_add] using
      Formula.lt (x:=d.D1+d.Q) (y:=int (d.r + d.omega)) hd
  · exact Formula.lt (x:=d.firstRow) (y:=int d.xi) hf
end Recipe

end MSSC.Edition2.Profile
