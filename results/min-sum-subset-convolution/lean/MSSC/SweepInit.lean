import MSSC.SweepHeader
import MSSC.SweepPatch

/-! Resolve the directory for a job, then apply all its initial values. -/
namespace MSSC.RAM.Flow.SweepK

variable {H W a b d j : Nat} {m : Mem} {xs : List (Nat × Nat)}

def init (j : Nat) := Cmd.seq (locate j) patch

theorem init_eval (ptr : m 49 = d) (table : m (d-3) = b) (index : m (b+j) = a)
    (num : m (a-1) = xs.length) (z : m 2 = 0) (one : m 3 = 1)
    (lo : 100 ≤ d) (mid : d ≤ b) (sep : b+j < a-1)
    (tape : QuotaK.Tape m a (pairs xs)) (far : Addr H W (a+2*xs.length))
    (safe : ∀ p ∈ xs, 80 ≤ p.1 ∧ p.1 < a ∧ Data W (p.2 : Int))
    (nd : (xs.map Prod.fst).Nodup) :
    ∃ t, Eval H W (init j) m t (8*xs.length+9) ∧ (∀ p ∈ xs, t p.1 = p.2) ∧
      (∀ j, j < 11 ∨ 15 < j → j ∉ xs.map Prod.fst → t j = m j) := by
  obtain ⟨s,first,src,len,fr⟩ := locate_eval ptr table index num one lo mid sep
    (far.down (by omega)) (far.down (j:=xs.length) (by omega)).data
  have read : QuotaK.Tape s a (pairs xs) :=
    QuotaK.tape_congr tape (fun i _ _ => fr i (by omega) (by omega))
  obtain ⟨t,second,out,keep⟩ := patch_eval ((fr 2 (by decide) (by decide)).trans z)
    ((fr 3 (by decide) (by decide)).trans one) src len read (by omega) far safe nd
  rw [show 8*xs.length+9 = 8+(8*xs.length+1) by omega]
  exact ⟨t,first.seq second,out,fun i hi away =>
    (keep i hi away).trans (fr i (by omega) (by omega))⟩

end MSSC.RAM.Flow.SweepK
