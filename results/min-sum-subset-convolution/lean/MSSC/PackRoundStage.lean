import MSSC.PackRoundTrial
import MSSC.PackRoundPopulation

/-! The coordinates are prepended. Thus writing a fresh lane never
requires unrolling a list in the step theorem. The number of false
cuts is measured before any kernel multiplicity is applied. -/
namespace MSSC.Edition2.Rounds
open MSSC.FloorFilter MSSC.FloorFilter.Packed

variable {C K n j B : Nat} {cs : List Lane} {g : DataSet C K} {live : Fin C → Bool}

structure Stage (g : DataSet C K) (live : Fin C → Bool) (n j : Nat)
    (cs : List Lane) : Prop where
  good : Good cs
  len : cs.length = j
  widths : ∀ b ∈ cs, b.1 = h n
  mass : 2^d n j * Select.total (active g cs live) ≤ K * pop live

theorem start (g : DataSet C K) (live : Fin C → Bool) (n : Nat) :
    Stage g live n 0 [] := by
  exact ⟨by simp [Good],rfl,by simp,
    by simpa [d] using false_le g [] live⟩

theorem Stage.bits_eq (s : Stage g live n j cs) : bits cs = e n j := by
  have width (xs : List Lane) (w : ∀ b ∈ xs, b.1 = h n) :
      (xs.map Prod.fst).sum = xs.length * h n := by
    induction xs with
    | nil => simp
    | cons b xs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
        w b List.mem_cons_self,ih fun a ha => w a (List.mem_cons_of_mem _ ha)]
      omega
  rw [bits,width cs s.widths,s.len,e,d]

theorem Stage.extend (s : Stage g live n j cs) {a : Select.Choice} {r : Nat}
    {f : Select.Choice → Int}
    (hb : 0 < B) (bound : ∀ c u, (gap g c u).natAbs < 2^B)
    (v : ExactScores g cs live B (h n) r f)
    (best : Minimizes (upper B (radix (h n))) f a) :
    Stage g live n (j+1) ((h n,a)::cs) := by
  refine ⟨lanes.mpr ⟨best.1.1,s.good⟩,by simp [s.len],?_,?_⟩
  · intro b u
    rcases List.mem_cons.mp u with rfl|hu
    · rfl
    · exact s.widths b hu
  · rw [d_step,Nat.pow_add,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (one_step g cs live hb bound s.good v best)) s.mass

theorem Stage.half (s : Stage g live n (jMax n K) cs) (p : 0 < K) :
    2 * Select.total (active g cs live) ≤ pop live := by
  apply Nat.le_of_mul_le_mul_left _ p
  rw [←Nat.mul_assoc,Nat.mul_comm K 2]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (last n K)) s.mass

end MSSC.Edition2.Rounds
