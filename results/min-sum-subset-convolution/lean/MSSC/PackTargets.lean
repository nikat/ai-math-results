import MSSC.Machine

/-! Exact decimal budgets for the self-contained algorithm. The target
starts at the unmodified input tape. Selecting a program after seeing
the input is disallowed by the order of the quantifiers. -/
namespace MSSC.Edition2
open RAM

structure Design where
  time : Nat
  space : Nat
  timeRate : Nat
  spaceRate : Nat
deriving DecidableEq, Repr

def timeUnit := 100000000
def spaceUnit := 100000
def rateUnit := 100000000000

def first : Design := ⟨280645755,258048,148875023711,136763506025⟩
def second : Design := ⟨280645846,257990,148875070308,136731000000⟩
def third : Design := ⟨280653197,257500,148878848941,136457143230⟩
def fourth : Design := ⟨280690649,256600,148898100013,135952000000⟩
def fifth : Design := ⟨280758776,255250,148933111895,135190996111⟩
def sixth : Design := ⟨280776115,254913,148942021166,135000000000⟩
def seventh : Design := ⟨280855400,253400,148982753582,134140000000⟩

def designs := [first,second,third,fourth,fifth,sixth,seventh]

/-- The time and space bases are exact rationals. Both factors use
a polynomial independent of the signed input tables. -/
def Bound (D : Design) : Prop :=
  ∃ (p : Program) (C d : Nat), ∀ (n β : Nat) (f g : Table n),
    Bounded β f → Bounded β g → ∃ steps : Nat,
      let t := run p (initial n β f g) steps
      t.halted = true ∧ Convolution f g (output n t) ∧
      t.elapsed * timeUnit ^ n ≤ C * (n+β+2)^d * D.time ^ n ∧
      space t * spaceUnit ^ n ≤ C * (n+β+2)^d * D.space ^ n

/-- Each pair in Table 1 uses its own fixed program. -/
def Claim : Prop := ∀ D ∈ designs, Bound D

theorem space_mono {D : Design} (h : Bound D) {s : Nat} (le : D.space ≤ s) :
    Bound {D with space := s} := by
  obtain ⟨p,C,d,run⟩ := h
  refine ⟨p,C,d,?_⟩
  intro n β f g hf hg
  obtain ⟨l,halt,ok,time,mem⟩ := run n β f g hf hg
  exact ⟨l,halt,ok,time,Nat.le_trans mem (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left le _))⟩

end MSSC.Edition2
