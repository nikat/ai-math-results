import MSSC.ChunkJob
import MSSC.ChunkFlush

/-! A current block supplies all the inputs of the bounded join.
Its unused suffix is accounted for by the balance invariant. -/
namespace MSSC.RAM.Flow.ChunkK.Job

variable {n H W D G : Nat} {m : Mem} {P : Job n} {xs ys : List OrderK.Report}

theorem Sound.discharge (ok : P.Sound H W) (cur : P.Current W m D xs ys)
    (le : xs.length ≤ P.L+2^n) (zero : m 2 = 0) (one : m 3 = 1)
    (start : m (P.d-1) = P.q) (final : Bool)
    (eq : D = (if final then P.M else 1)*G+P.bill xs) :
    ∃ t l, l ≤ passCost n P.w P.L xs.length + 44 ∧
      Eval H W (flush final) m t l ∧ t 2 = 0 ∧ t 3 = 1 ∧ t 27 = G ∧
      t 55 = ↑(if final then P.cap else P.q : Nat) ∧ P.header t G ∧
      (∀ j, QuotaK.retained j → j ≠ 55 → j ≠ P.q-7 →
        j < P.start ∨ P.q-8 ≤ j → t j = m j) := by
  have low : 80 ≤ P.a := by have := ok.low; have := Nat.two_pow_pos n; omega
  have lay := layout (M:=P.M) low (ok.last.down (Nat.le_trans ok.room (Nat.sub_le ..))) le
  have valid (z) (hz : z ∈ xs) := cur.balance.good z (List.mem_append_left _ hz)
  have f := cur.fixed
  exact flush_eval final P.s P.F P.opened P.pay P.ls xs ok.keys ok.pos ok.bound
    (fun z hz => (valid z hz).1) (fun z hz => (valid z hz).2) ok.large ok.width
    f.dim zero one f.axis f.x f.y f.mod f.base cur.dst start f.cap cur.data f.raw cur.tape
    ok.low (Nat.le_refl _) lay.weights lay.room (Nat.le_trans lay.stop ok.room)
    ok.last ok.masks eq cur.balance.fit ok.dc

end MSSC.RAM.Flow.ChunkK.Job
