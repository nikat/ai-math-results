import MSSC.PackProfileLetter
import MSSC.PackBankProgram

/-! Fix every local algorithm before choosing a global profile.
All sample sizes and all signed records use the same finite kernel. -/
namespace MSSC.Edition2.Profile
noncomputable section
open RAM.Flow.MosaicK CyclicBank
variable {D : Design} {c digit : ℕ}

structure Fixed (D : Design) (c digit : ℕ) where
  base : Sample D
  degree : ℕ
  localC : base.localChecks c
  sized : ∀ s : Sample D, s.N = base.N → s.Sized c degree
  K : ℕ
  engine : ScaledEngine (base.table.R*2^base.table.t) base.table.xs.length
    base.table.ys.length (base.table.R*base.table.zs.length)
    (base.front.length+base.back.length) base.cuts.length K (2^base.phi) 0 digit
  correct : engine.T = base.table.T
  shift : engine.δ = base.table.h-base.table.q

theorem fixed (valid : D ∈ designs) (hc : 2 ≤ c) (hd : 0 < digit) :
    Nonempty (Fixed D c digit) := by
  obtain ⟨N,cap⟩ := Sample.all_bounds D valid c
  obtain ⟨d,ok⟩ := cap (N+1) (Nat.le_succ _)
  let s : Sample D := ⟨N+1,0,0,1,valid,by decide,by decide,by decide,Nat.succ_pos _⟩
  have localC := (ok s rfl).1
  obtain ⟨K,E,correct,shift⟩ := s.kernel hc localC 0 digit hd
  exact ⟨⟨s,d,localC,fun p h => (ok p h).2.2,K,E,correct,shift⟩⟩

namespace Fixed
variable (F : Fixed D c digit)

def sample (i l j : ℕ) (hi : i ≤ l) (hl : l ≤ j) (hn : 0 < i+l+j) : Sample D :=
  ⟨F.base.N,i,l,j,F.base.hd,hi,hl,hn,F.base.hN⟩

theorem tensor {i l j : ℕ} (hi : i ≤ l) (hl : l ≤ j) (hn : 0 < i+l+j) :
    F.engine.T = (F.sample i l j hi hl hn).table.T :=
  F.correct

theorem prices {i l j : ℕ} (hi : i ≤ l) (hl : l ≤ j) (hn : 0 < i+l+j) :
    (F.sample i l j hi hl hn).Sized c F.degree := F.sized _ rfl

def Z := forCells F.engine
def X := F.Z.turn
def Y := F.X.turn

theorem free_roles : F.Z.T = F.base.table.T.tensor ∧
    F.X.T = (fun y z x => F.base.table.T.tensor x y z) ∧
    F.Y.T = (fun z x y => F.base.table.T.tensor x y z) := by
  simp only [Y,X,Z,CyclicBank.Plan.turn,forCells,F.correct]
  exact ⟨rfl,rfl,rfl⟩

abbrev Job := Task (F.base.table.R*2^F.base.table.t*F.base.table.xs.length)
  F.base.table.ys.length

theorem program {I : Type} {S : Scope I} {f : I → F.Job} {B : I → ℕ}
    (read : Input S f) (ready : ∀ i, Ready F.Z (f i) (S.h i) (B i) (S.data i))
    (len : Poly S.n (fun i => depth (f i))) (bound : Poly S.n B)
    (heap : Poly S.n (fun i => (S.h i).log2)) :
    ∃ out, Write S out (fun i => time digit (2^F.base.phi) (f i)) ∧
      ∀ i, Done F.Z (f i) (S.data i) (out i) :=
  CyclicBank.program F.Z read ready len bound heap

end Fixed

end
end MSSC.Edition2.Profile
