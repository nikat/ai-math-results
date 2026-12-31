import MSSC.ChunkDrain

/-! The decision after every group uses the two pointers and
the label count. The join is called only when the count exceeds L. -/
namespace MSSC.RAM.Flow.ChunkK
open Covering Covering.Tier CellSumK

variable {n H W d y a M w cap ans D G C : Nat} {m t : Mem}
    {xs ys zs ds : List OrderK.Report}

def check := Cmd.seq inspect (.branch 12 2 (flush false) .skip)
def step := Cmd.seq PayK.keyStep check

namespace Job
variable {P : Job n}

theorem Sound.check_eval (ok : P.Sound H W) (cur : P.Current W m D xs ys)
    (le : xs.length ≤ P.L+2^n) (zero : m 2 = 0) (one : m 3 = 1) (start : m (P.d-1) = P.q) :
    ∃ t l, l + P.credit t ≤ 10 + P.credit m ∧
      Eval H W check m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ P.Pending W t ys ∧
      (∀ j, QuotaK.retained j → j ≠ 55 →
        j < P.start ∨ P.start+2*P.span ≤ j → t j = m j) := by
  have head := ok.head
  have stop := ok.stop le
  obtain ⟨v,ev,test,keep⟩ := inspect_eval cur.fixed.base one start cur.data.size cur.dst
    head.2.1 (by omega) stop ok.last
  have fr (j : Nat) (hj : QuotaK.retained j) : v j = m j :=
    keep j (by unfold QuotaK.retained at hj; omega)
  have mid : P.Current W v D xs ys :=
    ok.stay cur (fun j hj _ _ => fr j hj.1) (fr 55 (by decide))
  have z := (keep _ (by decide)).trans zero
  have o := (keep _ (by decide)).trans one
  have cr := mid.credit.trans cur.credit.symm
  have testReg := ok.last.down (j:=12) (by omega)
  by_cases full : P.L < xs.length
  · obtain ⟨t,l,time,run,z',o',pending,save⟩ :=
      ok.drain mid le full z o ((keep _ (by omega)).trans start)
    refine ⟨_,_,?_,ev.seq (.thenPos testReg (test.mpr full) run (testReg.down (by decide))
      (Int.le_of_eq z')),z',o',pending,?_⟩
    · omega
    · intro j hj ne off
      exact (save j hj ne off).trans (fr j hj)
  · have neg : v 12 ≤ 0 := Int.not_lt.mp (fun h => full (test.mp h))
    exact ⟨v,_,by omega,ev.seq (.elseNonpos testReg neg (.skip v)),z,o,
      ⟨D,xs,mid,Nat.le_of_not_lt full⟩,fun j hj _ _ => fr j hj⟩

end Job
end MSSC.RAM.Flow.ChunkK
