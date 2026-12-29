import HeapBounds.PairingRates
import HeapBounds.SortingAccounts

/-! A direct finite accounting criterion. Each of the eight bills has
its own empirical coefficients. The final program is checked by its
total mean, with no separate record of intermediate potentials. -/
namespace HeapBounds.Inventory.Routed
open Truncation Truncation.Concrete Filter Topology
open Boundary Pricing Lower.ThirtyOne
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
set_option Elab.async false
attribute [local instance] c5 c6 c7

structure Bills (L : ℕ → Ledger) (s : Sequences) where
  ordinary : Mix (fun k => (L k).base) s.ordinary (fun _ _ => 1) 1
  firstFive : Mix (fun k => (L k).a5) s.firstFive (fun _ _ => 1) 1
  g6 : Mix (fun k => (L k).g6) s.g6 (fun _ _ => 1) 1
  g7 : Mix (fun k => (L k).g7) s.g7 (fun _ _ => 1) 1
  g8 : Mix (fun k => (L k).g8) s.g8 (fun _ _ => 1) 1
  j6 : Mix (fun k => (L k).a6) s.j6 (fun _ _ => 1) 1
  j7 : Mix (fun k => (L k).a7) s.j7 (fun _ _ => 1) 1
  j8 : Mix (fun k => (L k).a8) s.j8 (fun _ _ => 1) 1


variable {L : ℕ → Ledger}

def baseMix (c : Inventory.Count) (form : Score.Adjusted c predicted63)
    (i : Initial (fun k => (L k).base - avg (c k) / 64) (fun k => (L k).a5)) :
    Mix (fun k => (L k).base) kernels.series.ordinary (fun _ _ => 1) 1 := by
  have m := i.ordinaryMix.withCharge (form.forecast forecast63) (1/64)
  have ha : (fun k => (L k).base - avg (c k) / 64 + avg (c k) * (1/64)) =
      (fun k => (L k).base) := by funext k; ring
  have hb : (fun k => continuation kernels k + b63 * (1/64)) = kernels.series.ordinary := by
    funext k
    change continuation kernels k + b63 * (1/64) = baseSeq kernels.ordinary k
    unfold continuation baseSeq
    ring
  rw [ha,hb] at m
  exact m


def allBills (c : Inventory.Count) (form : Score.Adjusted c predicted63)
    (i : Initial (fun k => (L k).base - avg (c k) / 64) (fun k => (L k).a5))
    (s : Changes L) : Bills L kernels.series where
  ordinary := baseMix c form i
  firstFive := i.firstMix
  g6 := guardMix (k:=6) layer5 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .formation (by decide) (by decide) default63 _ _ _ s.mg6 (fun _ _ => 1) 1 s.fg6
  g7 := guardMix (k:=7) layer6 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .formation (by decide) (by decide) default127 _ _ _ s.mg7 (fun _ _ => 1) 1 s.fg7
  g8 := guardMix (k:=8) layer7 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .formation (by decide) (by decide) default255 _ _ _ s.mg8 (fun _ _ => 1) 1 s.fg8
  j6 := guardMix (k:=6) layer5 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .firstVisit (by decide) (by decide) default63 _ _ _ s.mj6 (fun _ _ => 1) 1 s.fj6
  j7 := guardMix (k:=7) layer6 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .firstVisit (by decide) (by decide) default127 _ _ _ s.mj7 (fun _ _ => 1) 1 s.fj7
  j8 := guardMix (k:=8) layer7 ⟨Empty.elim⟩ (by decide) (by norm_num [finishBound])
    .firstVisit (by decide) (by decide) default255 _ _ _ s.mj8 (fun _ _ => 1) 1 s.fj8

theorem Bills.laws {b a p} {e : Evidence b a p} (d : Bills L e.seq)
    (ok : ∀ᶠ k in atTop, (L k).valid k) : LocalLaws L p b a := by
  exact ⟨ok,
    d.ordinary.limit (.const 1) e.ordinary.limit,
    d.firstFive.limit (.const 1) e.firstFive.limit,
    d.g6.limit (.const 1) e.g6.limit, d.g7.limit (.const 1) e.g7.limit, d.g8.limit (.const 1) e.g8.limit,
    d.j6.limit (.const 1) e.j6.limit, d.j7.limit (.const 1) e.j7.limit, d.j8.limit (.const 1) e.j8.limit⟩

theorem Bills.conclude (d : Bills L kernels.series)
    (ok : ∀ᶠ k in atTop, (L k).valid k) :
    ∃ ρ ∈ Set.Icc (1.518976305912613:ℝ) 1.518976305944523,
      (∃ q : ℕ → Prog, (∀ n, AdmissibleAt n (q n)) ∧
        Tendsto (fun n : ℕ => mean n (q n) / (n:ℝ)) atTop (𝓝 ρ)) ∧
      limsup (fun n : ℕ => optCost n / (n:ℝ)) atTop ≤ ρ ∧
      ρ < 1.51898 ∧ Achievable 1.518977 := by
  obtain ⟨r,hr⟩ := raw_sequence
  obtain ⟨b,a,p,e,h⟩ := r.complete
  rw [← hr,← h] at d
  obtain ⟨ρ,numeric,conv,up,slope⟩ := certified_application (d.laws (e:=e) ok) e.rows
  exact ⟨ρ,numeric,all_sizes conv (ok.mono (fun _ hk => hk.2.2.2.2)),up,
    numeric.2.trans_lt (by norm_num),slope⟩


end
end HeapBounds.Inventory.Routed


#print axioms HeapBounds.Inventory.Routed.Bills.conclude
