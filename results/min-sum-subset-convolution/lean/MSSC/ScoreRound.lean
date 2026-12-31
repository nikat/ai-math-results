import MSSC.ScoreWorkers

/-! End-to-end factor selection from a genuine counter and moving
counters. The word bound accounts for every trial, even a rejection. -/
namespace MSSC.RAM.Flow.ScoreK
open Joint ExactFilter

variable {H W T D Q M u A N B d p j x : Nat} {m v t s : Mem} {R : Nat → Prop}
  {P g : Pool} {ps : List Pool} {c : Cmd} {reader : Nat → Cmd}

variable {K J n β b : Nat} {α : Type} {r : α → Int} {cs : Cells.Groups α}

def scoreWidth (n β J b : Nat) :=
  b*(J+1)+b+(trialBits n β J+(J+1))+trialBits n β J+(J+1)+5+Exact.filterWidth n β J

def round (J : Nat) (c : Nat → Cmd) (reader : Nat → Cmd) :=
  Exact.filterCmd J (fun j => command (c j) reader j)

def roundCost (n β J B K T : Nat) := Exact.filterCost n β J B K (9+price J T)

theorem round_eval {code : Nat → Cmd} (w : Mixed.Form r) (ready : ExactFilter.Ready r B K J ps cs)
    (large : K ≤ 2^n) (small : B ≤ n+β+10)
    (fixed : Fixed (Exact.stable R) s d (common (genuine w K cs::ps)) (J+1) (genuine w K cs).cap)
    (caps : ∀ P ∈ genuine w K cs::ps, P.cap ≤ 2^b)
    (first : Accepted code J B (J+1) (2^bitWidth J K) H W T (Exact.stable R) s
      (genuine w K cs) ps)
    (jobs : ∀ V, 0 < V → V ≤ 2^trialBits n β J →
      Readers reader V H W T (Exact.stable R) s ps)
    (width : scoreWidth n β J b ≤ W) (low : 100 ≤ d) (far : Addr H W d)
    (bound : s 56 = B) (size : s 57 = K) :
    ∃ v l, l ≤ roundCost n β J B K T ∧ Eval H W (round J code reader) s v l ∧
      Exact.Preserve (Exact.stable R) s v ∧ 0 < v 60 ∧
      v 60 = (ExactFilter.selected w B K J ps cs).prod ∧
      2 * Cells.falseHits (ExactFilter.trial r (v 60).toNat) cs ≤ cs.length := by
  unfold scoreWidth at width
  apply Exact.round_eval w ready large small _ (far.down (by omega)) (by omega) bound size
  have h := initial_bound (ps:=genuine w K cs::ps) (B:=B) (by
    intro P hp
    rcases List.mem_cons.mp hp with rfl|hm
    · simp only [genuine,List.length_map]; exact Joint.capacity ready.width
    exact ready.fits _ hm) (by
      intro P hp e he
      rcases List.mem_cons.mp hp with rfl|hm
      · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp he
        simp only [Greedy.encode,w.eq]
        exact ready.bound x hx
      exact ready.small _ hm e he)
  have den := common_le _ caps
  rw [List.length_cons,ready.size] at h den
  have allow : J+1 ≤ 2^(trialBits n β J+(J+1)) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by decide)
      (Nat.le_add_left ..))
  refine workers fixed h ready.moving ready.bitsPos (Nat.two_pow_pos _) (by decide)
    (Nat.le_of_eq ready.size) caps den allow ?_ ?_ (by omega) low far (by simp [ready.size]) (by simp [ready.size]) first jobs
  · rw [Nat.one_mul,ready.size]
    exact Nat.le_trans (trial_scale_le large small ready.bitsPos)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))
  · rw [Nat.one_mul,ready.size]
    exact trial_limit_le large small

end MSSC.RAM.Flow.ScoreK
