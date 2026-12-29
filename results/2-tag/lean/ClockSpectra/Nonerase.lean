import ClockSpectra.NoneraseCore

/-! An executable classifier for all 13³ ternary tables at cap two.
Its completeness is structural and includes a length bound of nine. -/
namespace ClockSpectra.NonErase
open Profile
variable {n : Nat}

def inCore (P : Table (Fin n)) (e : Fin n) : Bool :=
  (P e).isEmpty || (Prune.subsets (Prune.letters n)).any fun s =>
    decide (e ∈ s) && s.all fun i =>
      ((P i).length == 2) && (P i).all fun j => decide (j ∈ s)

def sink (P : Table (Fin n)) := (Prune.letters n).find? (inCore P)

theorem sink_spec {P : Table (Fin n)} {e : Fin n} (h : sink P = some e) :
    Realizes P (P e) zero := by
  have hh : inCore P e = true := List.find?_some h
  simp only [inCore,Bool.or_eq_true,List.isEmpty_iff,List.any_eq_true,Bool.and_eq_true,
    List.all_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
  rcases hh with h0|⟨s,_,he,hs⟩
  · exact Binary.erased h0
  · exact core_zero (S := fun j => j ∈ s) hs he

theorem sink_none {P : Table (Fin n)} (hc : ∀ i, (P i).length ≤ 2) (h : sink P = none) :
    HasClass P .I := by
  have hg (i) : inCore P i ≠ true := List.find?_eq_none.mp h i (Prune.mem_letters i)
  have hn (i) : P i ≠ [] := fun hi => hg i (by simp [inCore,hi])
  apply Binary.classI
  intro hp
  have hh := (Prune.coreTest_iff P).mpr (minimal_core hn hc hp)
  obtain ⟨s,hs,hg'⟩ := List.any_eq_true.mp hh
  obtain ⟨hne,ht⟩ := Bool.and_eq_true_iff.mp hg'
  have hne' : s ≠ [] := fun hh => by simp [hh] at hne
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ hne'
  exact hg e (Bool.or_eq_true_iff.mpr (.inr
    (List.any_eq_true.mpr ⟨s,hs,Bool.and_eq_true_iff.mpr ⟨decide_eq_true he,ht⟩⟩)))

def reduce (P : Rules) (e : Fin 3) : Rules := exchange (project P e) e 2

theorem reduce_erases (P : Rules) (e : Fin 3) : reduce P e 2 = [] := by
  have hx : transpose e 2 2 = e := (by decide : ∀ e : Fin 3, transpose e 2 2 = e) e
  simp [reduce,exchange,project,hx]

def classify (P : Rules) : Label :=
  match sink P with
  | none => .I
  | some e => Cost.classifySmall (reduce P e)

theorem classify_correct (P : Rules) (hc : ∀ i, (P i).length ≤ 2) :
    Settled P (classify P) 4 := by
  unfold classify
  cases hs : sink P with
  | none =>
    refine ⟨sink_none hc hs,fun m hm => ?_⟩
    change space .I m at hm
    rw [show m = zero from funext hm]
    exact ⟨0,by decide,[],rfl,realizes_nil P⟩
  | some e =>
    apply project_settled (sink_spec hs).2 (cap_bounded hc)
    apply exchange_settled (i := e) (j := 2)
    have cap : Cost.Capped 2 (reduce P e) := by
      refine ⟨reduce_erases P e,fun i => ?_⟩
      rw [reduce,exchange,List.length_map,project]
      split
      · exact Nat.zero_le _
      · exact hc _
    obtain ⟨c,hc',hh,hk⟩ := Cost.checkCap_sound Cost.checked_small.2 (reduce P e) cap
    change Settled (reduce P e) (Cost.classifySmall (reduce P e)) 4
    rw [Cost.classifySmall,hc']
    exact ⟨hh,hk⟩

theorem all_tables (P : Rules) (hc : ∀ i, (P i).length ≤ 2) :
    HasClass P (classify P) := (classify_correct P hc).1

end ClockSpectra.NonErase
