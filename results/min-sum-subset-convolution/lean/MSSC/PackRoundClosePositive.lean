import MSSC.PackRoundCloseAll

/-! Add the contributions of the newly closed cells. Every cell
participates in exactly one round, so the sum identity holds for
arbitrary signed weights. Nonnegative weights detect existence. -/
namespace MSSC.Edition2.Dense

theorem total_nonneg {n : Nat} {f : Fin n → Int} (nn : ∀ i, 0 ≤ f i) : 0 ≤ total n f :=
  Rounds.sum_nonneg nn

theorem total_pos_iff {n : Nat} {f : Fin n → Int} (nn : ∀ i, 0 ≤ f i) :
    0 < total n f ↔ ∃ i, 0 < f i := by
  have zero : total n f = 0 ↔ ∀ i, f i = 0 := Rounds.cut_sum_zero nn
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply Int.ne_of_gt h
    exact zero.mpr fun i => by
      have a : ¬ 0 < f i := fun pos => no ⟨i,pos⟩
      have := nn i
      omega
  · rintro ⟨i,pos⟩
    have ne : total n f ≠ 0 := fun h => Int.ne_of_gt pos (zero.mp h i)
    have := total_nonneg nn
    omega

namespace Trial
open Block Contraction

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p) (t : Nat → Trial)
    (o : Output) (l : Leg) (j : Nat) (g : Rounds.DataSet v.cellCount v.cutCount)
    (live done : Nat → v.Place → Bool) (s n : Nat)
    (sweep : Rounds.Sweep g n s live done (fun i => (t i).cs))
    (enough : v.cellCount < 2^s)
    (fixed : ∀ i < s, data v (t i) = g)
    (gate : ∀ i < s, ∀ c : v.Place, (t i).gate c.val = if done i c then 1 else 0)
    (f : v.Place → v.Part → Int)

include sweep enough fixed gate

theorem sum_all
    (wt : ∀ i < s, ∀ c u, ((t i).Z (v.T c)).2 *
      (((t i).X (v.A c u)).2 * ((t i).Y (v.B c u)).2) = f c u) :
    (total s fun i => corrected v (t i.val) o l j) =
      total v.cellCount fun c => total v.cutCount fun u =>
        if Rounds.gap g c u = 0 ∧ dest v o l c u = j then
          (v.multiplicity c : Int) * f c u else 0 := by
  let pay := fun c u => if Rounds.gap g c u = 0 ∧ dest v o l c u = j then
    (v.multiplicity c : Int) * f c u else 0
  let term := fun (i : Fin s) c u => if done i.val c then pay c u else 0
  have step (i : Fin s) : corrected v (t i.val) o l j =
      total v.cellCount fun c => total v.cutCount (term i c) := by
    unfold corrected
    apply total_congr
    intro c
    apply total_congr
    intro u
    by_cases on : done i.val c = true
    · have pass := sweep.pass_iff i.isLt c on u
      simp only [fixed i.val i.isLt,pass,mass,gate i.val i.isLt,on,ite_true,Int.mul_one,
        wt i.val i.isLt,term,pay]
    · simp [mass,gate i.val i.isLt,on,term]
  rw [total_congr step,total_flip]
  apply total_congr
  intro c
  rw [total_flip]
  apply total_congr
  intro u
  exact (total_range s (fun i => if done i c then pay c u else 0)).trans
    (sweep.history.sum enough c (pay c u))

theorem positive_all (pos : ∀ c u, 0 ≤ f c u)
    (wt : ∀ i < s, ∀ c u, ((t i).Z (v.T c)).2 *
      (((t i).X (v.A c u)).2 * ((t i).Y (v.B c u)).2) = f c u) :
    0 ≤ (total s fun i => corrected v (t i.val) o l j) ∧
    (0 < (total s fun i => corrected v (t i.val) o l j) ↔
      ∃ c u, Rounds.gap g c u = 0 ∧ dest v o l c u = j ∧ 0 < f c u) := by
  rw [sum_all v t o l j g live done s n sweep enough fixed gate f wt]
  let pay := fun c u => if Rounds.gap g c u = 0 ∧ dest v o l c u = j then
    (v.multiplicity c : Int) * f c u else 0
  have nn (c : v.Place) (u : v.Part) : 0 ≤ pay c u := by
    unfold pay
    split
    · exact Int.mul_nonneg (Int.natCast_nonneg _) (pos c u)
    · exact Int.le_refl _
  have row (c : v.Place) : 0 ≤ total v.cutCount (pay c) := total_nonneg (nn c)
  refine ⟨total_nonneg row,?_⟩
  rw [total_pos_iff row]
  apply exists_congr
  intro c
  rw [total_pos_iff (nn c)]
  apply exists_congr
  intro u
  unfold pay
  split
  next hit =>
    simp only [hit.1,hit.2,true_and]
    constructor
    · intro large
      by_cases zero : f c u = 0
      · rw [zero,Int.mul_zero] at large
        omega
      · have := pos c u
        omega
    · exact Int.mul_pos (Int.natCast_pos.mpr (v.multiplicity_pos c))
  next miss => omega

end Trial
end MSSC.Edition2.Dense
