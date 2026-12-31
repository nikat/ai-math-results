import MSSC.PackBankFee

/-! One fixed RAM subroutine handles every task size, layout and
residue width of the same finite tensor. -/
namespace MSSC.Edition2.CyclicBank
open RAM RAM.Flow Kron RAM.Flow.MosaicK FuseK RingK FoldK BankK

variable {I : Type} {S : Scope I} {a₁ b c K J digit : Nat}
    (Z : CyclicBank.Plan a₁ b c K J digit)
    {f : I → Task a₁ b} {B : I → Nat}

theorem words (len : Poly S.n (fun i => depth (f i)))
    (bound : Poly S.n B) (heap : Poly S.n (fun i => (S.h i).log2)) :
    Poly S.n (fun i => width Z (f i) (S.h i) (B i)) := by
  have a := ((len.add (bound.add bound)).add (.const _ 2)).pow (degree Z)
  have m : Poly S.n (fun i => (f i).m) := len.le fun _ => by unfold depth;omega
  have k := (m.le (b:=fun i => (f i).m/K) fun _ => Nat.div_le_self ..).add (.const _ 1)
  have w := (((Poly.const S.n (Z.δ*K)).mul k).add k).add (.const _ 2)
  exact (a.add w).add (heap.add (.const _ 2))

theorem overhead (len : Poly S.n (fun i => depth (f i))) (bound : Poly S.n B) :
    Poly S.n (fun i => multiplier Z (f i) (B i)) := by
  have a := (len.add (bound.add bound)).add (.const _ 2)
  have k := (((Poly.const S.n (0+1)).mul a).add (.const _ digit)).add (.const _ 1)
  have m : Poly S.n (fun i => (f i).m/K+1) := len.le fun i => by
    have := Nat.div_le_self (f i).m K
    unfold depth
    omega
  have z := (((Poly.const _ 20).mul k).add ((Poly.const _ 4).mul m)).add (.const _ 100)
  have p := (a.pow (FuseK.degree (a₁^K) (b^K) (c^K) Z.plan.length 0 0 digit)).mul
    (.const _ (J^K))
  exact (Poly.const _ 3).mul (((p.add (.const _ 18)).add z).add (.const _ 42))

theorem program (read : Input S f) (ready : ∀ i, Ready Z (f i) (S.h i) (B i) (S.data i))
    (len : Poly S.n (fun i => depth (f i))) (bound : Poly S.n B)
    (heap : Poly S.n (fun i => (S.h i).log2)) :
    ∃ out, Write S out (fun i => time digit J (f i)) ∧
      ∀ i, Done Z (f i) (S.data i) (out i) := by
  let out := fun i => Classical.choose (run (ready i))
  have ok (i : I) := Classical.choose_spec (run (ready i))
  refine ⟨out,?_,fun i => (ok i).1⟩
  have init := read.start K fun i => (ready i).high
  let d := fun i => (f i).header (S.data i) K
  have ev : Write (S.update d) out (fun i => duration Z (f i) (B i)) :=
    Rebase.program (scaledCall Z.plan 0 digit Z.δ)
      (words Z len bound heap) fun i => (ok i).2
  exact (init.seq ev).reprice (overhead Z len bound) fun i => by
    rw [Nat.zero_add]; exact time_le ..

end MSSC.Edition2.CyclicBank
