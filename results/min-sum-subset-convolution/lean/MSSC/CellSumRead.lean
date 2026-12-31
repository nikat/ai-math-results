import MSSC.CellSumLoop

/-! A row producer can use any order. The fixed tail of its program
performs exact division at each open cell and sums the quotients. -/
namespace MSSC.RAM.Flow.CellSumK
open Covering Covering.Tier Mixed ExactFilter

variable {n β k J t i V H W T d b : Nat} {f g h : Table n} {v m : Mem}
    {R : Nat → Prop} {c : Cmd}
    (s : Tier.Plan n) (F : Fin n → Bool) (opened : Join.Label n → Bool)
    (maps : Nat → MapSpec n)

def work (xs : List Row) := 12*xs.length + 1

def Produces (c : Cmd) (xs : List Row) (P : Joint.Pool) (V H W T : Nat)
    (R : Nat → Prop) (v : Mem) :=
  ∀ m, ScoreK.Anchor R v m → m 2 = 0 → m 3 = 1 → m 46 = V → m 55 = P.cap →
    ∃ z l a, ∃ ys : List Row, l + work xs ≤ T ∧ Eval H W c m z l ∧
      z 2 = 0 ∧ z 3 = 1 ∧ z 24 = ↑(a : Nat) ∧ z 25 = ↑ys.length ∧ z 27 = 0 ∧
      80 ≤ a ∧ Addr H W (a+3*ys.length) ∧ List.Perm ys xs ∧ Tape z a ys ∧
      z 55 = P.cap ∧ z 54 = m 54 ∧ ScoreK.Frame R m z

theorem consume {xs : List Row} {P : Joint.Pool}
    (make : Produces c xs P V H W T R v)
    (ok : ∀ x ∈ xs, Good W x) (fit : Data W ↑(count V P)) (eq : (xs.map Row.value).sum = count V P)
    (clean : ∀ j, R j → stable j) :
    ScoreK.Reader (.seq c loop) true P V H W T R v := by
  intro m anc z one mod size
  obtain ⟨u,l,a,ys,time,init,zero,unit,src,rem,acc,lo,far,perm,input,cap,same,fr⟩ :=
    make m anc z one mod (size rfl)
  have value : 0+(ys.map Row.value).sum = count V P := by
    rw [Nat.zero_add,← eq]
    exact (perm.map Row.value).sum_nat
  obtain ⟨t,run,_,_,ans,keep⟩ :=
    loop_eval (A:=0) zero unit src rem acc input (fun x hx => ok x (perm.mem_iff.mp hx))
      lo far (by rw [value]; exact fit)
  rw [value] at ans
  refine ⟨_,_,?_,init.seq run,(keep 2 (by decide)).trans zero,(keep 3 (by decide)).trans unit,
    ans,(keep 55 (by decide)).trans cap,(keep 54 (by decide)).trans same,?_⟩
  · rw [perm.length_eq]
    exact time
  · intro j hj
    refine Eq.trans (keep j ?_) (fr j hj)
    rcases hj with h | h
    · exact clean j h
    · unfold stable; omega

end MSSC.RAM.Flow.CellSumK
