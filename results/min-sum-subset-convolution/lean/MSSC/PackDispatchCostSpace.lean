import MSSC.PackDispatchCostTime

/-! One reusable interval for all batches. The polynomial exponent
depends only on the fixed digit algorithm and bank parameters. -/
namespace MSSC.Edition2.Profile
open RAM.Flow

def dispatchDegree (digit J K : ℕ) :=
  max (5*FoldK.workDegree 0 digit) (5+(J.log2+1)*K) + 1

private theorem bank_degree (n J K : ℕ) :
    8*J^K + 20 ≤ (n+2)^(5+(J.log2+1)*K) := by
  have h : J^K ≤ (2^(J.log2+1))^K :=
    Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _
  have pos : 1 ≤ (2^(J.log2+1))^K := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
  apply Nat.le_trans _ (Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) _)
  rw [Nat.pow_add,Nat.pow_mul,show (2:ℕ)^5 = 32 by rfl]
  omega

theorem dispatch_degree {v n : ℕ} (depth : v ≤ 16*(n+1)) (digit J K : ℕ) :
    ((v+0+2)^FoldK.workDegree 0 digit + 8*J^K) + 20 ≤
      (n+2)^dispatchDegree digit J K := by
  have pos : 0 < n+2 := by omega
  have ext : v+0+2 ≤ (n+2)^5 := by
    have x : 16 ≤ (n+2)^4 := Nat.pow_le_pow_left (show 2 ≤ n+2 by omega) 4
    rw [Nat.pow_succ]
    exact Nat.le_trans (by omega) (Nat.mul_le_mul_right _ x)
  rw [Nat.add_assoc,dispatchDegree,Nat.pow_succ,Nat.mul_comm _ (n+2)]
  apply Nat.le_trans _ (Nat.mul_le_mul_right _ (show 2 ≤ n+2 by omega))
  rw [Nat.two_mul]
  refine Nat.add_le_add ?_ ((bank_degree n J K).trans (Nat.pow_le_pow_right pos (le_max_right ..)))
  apply Nat.le_trans (Nat.pow_le_pow_left ext _)
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right pos (le_max_left ..)

private theorem peak_arithmetic {x y z u w p m a : ℕ}
    (pos : 0 < m) (hx : x ≤ m) (hy : y ≤ m) (hz : z ≤ m) (hu : u ≤ m)
    (hw : w ≤ m) (hp : p+20 ≤ a) (base : ℕ) :
    base+2*x+1+3*y+3*z+3*u+7+p*w+1 ≤ base+a*m := by
  have paid := Nat.mul_le_mul_left p hw
  have total := Nat.mul_le_mul_right m hp
  rw [Nat.add_mul] at total
  omega

namespace Sample
noncomputable section
variable {D : Design} (s : Sample D) {c d j : ℕ}

theorem dispatch_peak (hc : 2 ≤ c) (sized : s.Sized c d)
    (slots : List ℕ) (ok : (List.range s.n).Perm slots)
    (step : j ≤ Rounds.jMax s.n s.K) (digit K base : ℕ) :
    let z := s.dispatch slots ok (Rounds.tau s.n s.K s.t j)
    ∀ i k, (z.parcel i k).peak (Rounds.e s.n j) j digit (2^s.phi) K base ≤
      base + budget D.spaceRate (d+dispatchDegree digit (2^s.phi) K) s.n *
        2^dispatchExtra s.n digit := by
  intro z i k
  let w := z.parcel i k
  let m := budget D.spaceRate d s.n * 2^dispatchExtra s.n digit
  have pos : 0 < m := Nat.mul_pos (budget_pos ..) (Nat.two_pow_pos _)
  have streams : w.live*w.v.streamPrice ≤ m := by
    refine w.streams_peak.trans ?_
    change 2^((s.pattern slots ok _).n+Rounds.tau s.n s.K s.t j) ≤ m
    rw [s.pattern_length]
    have u := (Rounds.tau_le s.n s.K s.t j).trans (s.t_log2.trans s.K_bits)
    exact (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left u s.n)).trans
      ((s.space_width sized).trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)))
  have cells : w.nTargets ≤ budget D.spaceRate d s.n :=
    (z.target_bound i k).trans ((s.dispatch_cells slots ok _).trans (s.space_cells hc sized))
  have tensor : s.stepTensor j digit ≤ m :=
    (s.tensor_peak step digit).trans (Nat.mul_le_mul_right _ (s.space_tensor sized))
  obtain ⟨_,x,y,v⟩ := w.streams
  rw [budget_add,Nat.mul_assoc]
  exact peak_arithmetic pos (x.trans streams) (y.trans streams) (v.trans streams)
    (Nat.mul_le_mul cells (s.dispatch_offsets step digit)) tensor
    (dispatch_degree (s.dispatch_depth step) digit (2^s.phi) K) base

theorem dispatch_space (hc : 2 ≤ c) (sized : s.Sized c d)
    (slots : List ℕ) (ok : (List.range s.n).Perm slots)
    (step : j ≤ Rounds.jMax s.n s.K) {digit K base dest : ℕ}
    (room : base + budget D.spaceRate (d+dispatchDegree digit (2^s.phi) K) s.n *
      2^dispatchExtra s.n digit ≤ dest) :
    (s.dispatch slots ok (Rounds.tau s.n s.K s.t j)).Space
      (Rounds.e s.n j) j digit (2^s.phi) K base dest :=
  ⟨(Nat.le_add_right ..).trans room,
    fun i k => (s.dispatch_peak hc sized slots ok step digit K base i k).trans room⟩

end
end Sample
end MSSC.Edition2.Profile
#print axioms MSSC.Edition2.Profile.Sample.dispatch_space
