import MSSC.SweepState

/-! The producer can overwrite both streams on every iteration.
Only the current requests enter the bank. -/
namespace MSSC.RAM.Flow.SweepK
open CollectK

variable {δ : Type} {H W x y V r d j : Nat} {m t v : Mem} {R : Nat → Prop}
    {body : Cmd} {tasks : List δ} {jobs : δ → List Request} {cost : δ → Nat}
    {xs ys : List Request}

def Batch (kernel : Cmd) (H W x y V : Nat) (m : Mem) (xs : List Request) (price : Nat) :=
  ∀ d r, Cursor x V d r m → Enough W m xs →
    ∃ t l, l ≤ price ∧ Eval H W kernel m t l ∧ Cursor x V d r t ∧ Delta y m t xs

theorem runs_of_batch {kernel : Cmd} {price : Nat}
    (loc : Targets y xs)
    (make : ∀ m, Cursor x V d r m → ScoreK.Anchor (BundleK.fixed R) v m →
      ∃ s l b, l+b ≤ price ∧ Eval H W body m s l ∧ Cursor x V d r s ∧
        (∀ j, zone y j → s j = m j) ∧ Batch kernel H W x y V s xs b) :
    Runs (.seq body kernel) H W x y V d R v r xs price := by
  intro m cur anc room
  obtain ⟨s,l,b,time,prep,ready,keep,ok⟩ := make m cur anc
  have fits : Enough W s xs := by
    intro e he
    rw [keep _ (by have := loc e he; unfold zone; omega)]
    exact room e he
  obtain ⟨t,k,le,run,next,step⟩ := ok d r ready fits
  refine ⟨_,_,by omega,prep.seq run,next,?_⟩
  intro j hj
  rw [step _ hj,keep _ hj]

end MSSC.RAM.Flow.SweepK
