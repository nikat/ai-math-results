import MSSC.PackStationary

/-! Exact correction with a free role. A genuine cut contributes
its weight multiplied by the cardinality of the stationary kernel. -/
namespace MSSC.Edition2.Dense
open Block Contraction FloorFilter FloorFilter.Packed

theorem total_add {n : Nat} (f g : Fin n → Int) :
    total n f + total n g = total n (fun i => f i+g i) :=
  (Pack.accum_add _ f g).symm

namespace Trial
variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p)
    (t : Trial) (o : Output) (l : Leg) (c : v.Place) (u : v.Part) (j : Nat)

def correction := total v.cellCount fun z =>
  total (2^v.t) fun a => total v.cutCount fun b => refund v t o l z a b j

def corrected := total v.cellCount fun z =>
  total v.cutCount fun b =>
    if Rounds.pass (data v t) t.cs z b ∧ dest v o l z b = j then
      (v.multiplicity z : Int) * mass v t z b
    else 0

theorem stationary_sum (format : p.Format) (sound : v.Sound) :
    (total (2^v.t) fun a => t.term v o l c a u j + refund v t o l c a u j) =
    if Rounds.pass (data v t) t.cs c u ∧ dest v o l c u = j then
      (v.multiplicity c : Int) * mass v t c u
    else 0 := by
  refine (total_congr (fun a => added v t o l c a u format sound j)).trans ?_
  rw [total_range _ (fun a =>
    if v.maskMotion c a == 0 then contribution v t o l c u j else 0)]
  rw [weighted_count,v.multiplicity_eq,contribution]
  split <;> simp

theorem exact (format : p.Format) (sound : v.Sound) :
    t.result v o l j + correction v t o l j = corrected v t o l j := by
  rw [result,correction,total_add]
  apply total_congr
  intro z
  rw [amount,total_add]
  refine (total_congr (fun a => total_add _ _)).trans ?_
  rw [total_flip]
  exact total_congr fun b => stationary_sum v t o l z b j format sound

theorem by_cell :
    corrected v t .cell .z c.val = total v.cutCount fun b =>
      if Rounds.pass (data v t) t.cs c b then (v.multiplicity c:Int)*mass v t c b else 0 := by
  unfold corrected total
  refine (singleton (List.nodup_finRange _) _ c (List.mem_finRange _) ?_).trans ?_
  · intro q ne
    by_cases e : q=c
    · exact e
    · exact False.elim (ne (absent _ _ fun i _ => by
        rw [ite_eq_right (fun h => e (Fin.ext h.2))]))
  · simp only [dest,and_true]

theorem count_eq (one : ∀ u, mass v t c u = 1) :
    corrected v t .cell .z c.val = Rounds.corrected (data v t) t.cs v.multiplicity c := by
  rw [by_cell,Rounds.corrected,Rounds.count,← Pack.mul_accum]
  exact total_congr fun b => by rw [one];split <;> simp

end Trial
end MSSC.Edition2.Dense
