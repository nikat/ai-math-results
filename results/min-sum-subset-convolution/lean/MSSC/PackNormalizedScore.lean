import MSSC.PackCorrected
import MSSC.PackNormalizedRead
import MSSC.PackRoundTrial

/-! Normalize the corrected count at the current cell before
comparing candidates. Unused cells have no constraint on weights. -/
namespace MSSC.Edition2.Dense.Trial
open Block FloorFilter FloorFilter.Packed Pack

variable {m d r : Nat} {p : Sheet m d r} (v : Pattern p) (t : Trial)

def priceOf (live : v.Place → Bool) :=
  Rounds.score (t.data v) t.cs live v.multiplicity v.t

theorem priceOf_eq (live : v.Place → Bool) :
    priceOf v t live =
      (↑(2^v.t:Nat):Int) * Rounds.over live (Rounds.count (t.data v) t.cs) :=
  Rounds.normalize_eq _ _ live v.multiplicity_dvd (fun _ _ => rfl)

theorem normalize_table (live : v.Place → Bool)
    (one : ∀ c, live c = true → ∀ u, t.mass v c u = 1) :
    Rounds.normalize (fun c : v.Place => t.corrected v .cell .z c.val)
      live v.multiplicity v.t = priceOf v t live := by
  rw [priceOf_eq]
  exact Rounds.normalize_eq _ _ live v.multiplicity_dvd
    (fun c h => t.count_eq v c (one c h))

variable {I : Type} {S : Scope I} {v : I → Pattern p} {t : I → Trial}
    {live : ∀ i, (v i).Place → Bool}

theorem read_score (h : Pattern.Input S v) (quota : Reads S (fun i => (v i).z.j))
    (cnt : Reads S (fun i => (v i).cellCount))
    (on : Read (S.pick (fun i => (v i).cellCount)) (fun a => if live a.1 a.2 then 1 else 0))
    (one : ∀ i c, live i c = true → ∀ u, (t i).mass (v i) c u = 1)
    (read : Read (S.pick (fun i => (v i).cellCount))
      (fun a => (t a.1).corrected (v a.1) .cell .z a.2.val)) :
    Scan S (fun i => priceOf (v i) (t i) (live i)) (fun i => (v i).cellCount) := by
  have ctx := View.pick S (fun i => (v i).cellCount)
  have mult := (h.view ctx).read_multiplicity (c:=fun a => a.2) (quota.view ctx) cnt.index
  have scale := (Reads.const _ 2).power h.t h.T
  have loop := read_normalize (r:=fun i => (v i).t)
    (entry:=fun i c => (t i).corrected (v i) .cell .z c.val)
    (live:=live) (κ:=fun i => (v i).multiplicity) cnt scale on read mult
  exact loop.congr fun i => normalize_table _ _ _ (one i)

end MSSC.Edition2.Dense.Trial
