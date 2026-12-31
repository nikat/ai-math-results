import MSSC.ScoreFamily

/-! The moving capacity is its report count at modulus one. For a
whole-slice prefix, the product of the cell capacity and the number
of open cells is at most the total number of cuts in the split. -/
namespace MSSC.RAM.Flow.ScoreK
open Covering Covering.Tier Joint ExactFilter

variable {n : Nat} (s : Plan n) (F : Fin n → Bool)
  (opened : Join.Label n → Bool) (maps : Nat → MapSpec n)
  (β k : Nat) (f g h : Table n) {J t : Nat}

theorem cuts_bound : s.cuts.length ≤ 2^(2*n) := by
  have bound (xs ys : List (Index n)) :
      (Join.validLabels xs ys).length ≤ xs.length * ys.length := by
    rw [Join.validLabels,Join.pairs_length]
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih List.countP_le_length
  have len := s.exact_pairs.length_eq
  rw [Join.recipients,List.length_map] at len
  have size (xs : List (Index n)) (nd : xs.Nodup) : xs.length ≤ 2^n :=
    Nat.le_trans (nd.length_le_of_subset (fun i _ => List.mem_finRange i))
      (Nat.le_of_eq List.length_finRange)
  rw [len,Nat.two_mul,Nat.pow_add]
  exact Nat.le_trans (bound s.ts s.js) (Nat.mul_le_mul (size _ s.ht) (size _ s.hj))

theorem active_bound : (s.active F opened maps).length ≤ 2^(2*n) := by
  rw [Plan.active,List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _)
    (Nat.le_trans (s.cells_length F opened (s.stageMap F maps)) (cuts_bound s))

theorem genuine_cap_le :
    (Joint.genuine (shiftedInputForm β f g k h s.r) (s.capacity F)
      (s.active F opened maps)).cap ≤ 2^(3*n) := by
  rw [show 3*n = n+2*n by omega,Nat.pow_add]
  exact Nat.mul_le_mul (s.capacity_le F) (active_bound s F opened maps)

theorem genuine_cap_whole (whole : s.Whole F) :
    (Joint.genuine (shiftedInputForm β f g k h s.r) (s.capacity F)
      (s.active F opened maps)).cap ≤ 2^(2*n) := by
  change s.capacity F * (s.active F opened maps).length ≤ _
  rw [Nat.mul_comm,Plan.active,List.length_map]
  apply Nat.le_trans (Nat.mul_le_mul_right _ (List.length_filter_le _ _))
  rw [s.probes_total F opened maps whole,← splitCuts_length n s.B s.order]
  exact cuts_bound s

theorem moving_cap_le (i : Nat) :
    (Readout.moving s.r (s.encoder β k f g h) (s.probes F opened maps) i).cap ≤
      2^((maps i).bits+2*n) := by
  have hit : ∀ e : Select.Event, keep 1 e = true := by intro e; simp [keep,ExactFilter.hit]
  have all (P : Pool) : count 1 P = P.events.length := by
    rw [count,List.filter_eq_self.mpr (fun e _ => hit e)]
  have bound := ShiftK.total_bound (s.stagePlan F maps i) (β:=β) (k:=k)
    (Q:=1) (f:=f) (g:=g) (h:=h)
  rw [ShiftK.sum_eq,← ShiftK.answer,s.stage_answer,all] at bound
  exact bound

theorem pool_caps_tight (whole : s.Whole F) (small : ∀ i < J, (maps i).bits ≤ t) :
    ∀ P ∈ Joint.genuine (shiftedInputForm β f g k h s.r) (s.capacity F) (s.active F opened maps) ::
      s.movers F opened maps β k f g h J, P.cap ≤ 2^(t+2*n) := by
  intro P hp
  rcases List.mem_cons.mp hp with rfl | hm
  · exact Nat.le_trans (genuine_cap_whole s F opened maps β k f g h whole)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..))
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
  exact Nat.le_trans (moving_cap_le s F opened maps β k f g h i)
    (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (small i (List.mem_range.mp hi)) _))

theorem pool_caps (whole : s.Whole F) (small : ∀ i < J, (maps i).bits ≤ t) :
    ∀ P ∈ Joint.genuine (shiftedInputForm β f g k h s.r) (s.capacity F) (s.active F opened maps) ::
      s.movers F opened maps β k f g h J, P.cap ≤ 2^(t+3*n) :=
  fun P hp => Nat.le_trans (pool_caps_tight s F opened maps β k f g h whole small P hp)
    (Nat.pow_le_pow_right (by decide) (by omega))

end MSSC.RAM.Flow.ScoreK
