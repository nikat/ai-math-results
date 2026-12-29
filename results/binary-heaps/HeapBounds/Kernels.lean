import HeapBounds.Ordinary

/-! Price input for the height-50 calculation. All height dependence is
defined by the routing operator. Neither one-step inequalities in height
nor values of any infinite series are required here. -/
namespace HeapBounds.Truncation
open Routing Pricing
noncomputable section

structure Kernels where
  ordinary : Visits 5 1 51
  firstFive : Switch 5 1
  g6 : Switch 6 0
  g7 : Switch 7 0
  g8 : Switch 8 0
  j6 : Switch 6 1
  j7 : Switch 7 1
  j8 : Switch 8 1

def Kernels.series (d : Kernels) : Sequences where
  ordinary := baseSeq d.ordinary
  firstFive := changeSeq d.firstFive scale5
  g6 := changeSeq d.g6 (y/128)
  g7 := changeSeq d.g7 (q7/256)
  g8 := changeSeq d.g8 (q8/512)
  j6 := changeSeq d.j6 (scale6*accept6)
  j7 := changeSeq d.j7 scale7
  j8 := changeSeq d.j8 scale8

/-- Five exact integer tally checks and six finite bounds on the total
variation of the signed prefixes omitted from the implementation. -/
structure Tables where
  base : Tally 5 14 massR
  at5 : Tally 5 13 mass5
  at6 : Tally 6 13 mass6
  at7 : Tally 7 13 mass7
  at8 : Tally 8 13 mass8
  guard6 : Omitted 5891436697810
  guard7 : Omitted 598146373070
  guard8 : Omitted 1712647772979
  first6 : Omitted 1410958453623
  first7 : Omitted 415861237657
  first8 : Omitted 406419264455

def noOmission : Omitted 0 where
  size := 0
  weight := fun _ => 0
  delta := fun _ => 0
  charge := by simp
  variation := by simp

def retained {k s : ℕ} {d a : ℝ} (p : Switch k s) (scale : ℝ)
    (t : Tally k 13 d) (o : Omitted a) : ℝ :=
  scale * t.grid.retain (t.observed p.diff) - o.value

structure Centers (p : Kernels) (t : Tables) : Prop where
  ordinary : CenterCheck 15190252181447340969 (baseData p.ordinary t.base).center
  atFive : CenterCheck (-77245532640542) (retained p.firstFive scale5 t.at5 noOmission)
  formations : CenterCheck (-278747881121914)
    (retained p.g6 (y/128) t.at6 t.guard6 + retained p.g7 (q7/256) t.at7 t.guard7 +
     retained p.g8 (q8/512) t.at8 t.guard8)
  firsts : CenterCheck (-133128891154529)
    (retained p.j6 (scale6*accept6) t.at6 t.first6 + retained p.j7 scale7 t.at7 t.first7 +
     retained p.j8 scale8 t.at8 t.first8)

theorem Centers.raw {p : Kernels} {t : Tables} (h : Centers p t) :
    ∃ r : Raw, r.seq = p.series := by
  have hy := supply.1
  have hv := supply.2.2.1
  have h7 := supply.2.2.2.1
  have h8 := supply.2.2.2.2.1
  have hw : 0 < w6 := by unfold w6; positivity
  have hw' : 0 < w7 := by unfold w7; positivity
  have hac : 0 < accept6 := by rw [accept6_exact]; positivity
  let r : Raw :=
    { ordinary := baseData p.ordinary t.base
      firstFive := changeData (by decide) (by unfold scale5; positivity) p.firstFive t.at5 noOmission
      g6 := changeData (by decide) (by positivity) p.g6 t.at6 t.guard6
      g7 := changeData (by decide) (by positivity) p.g7 t.at7 t.guard7
      g8 := changeData (by decide) (by positivity) p.g8 t.at8 t.guard8
      j6 := changeData (by decide) (by unfold scale6; positivity) p.j6 t.at6 t.first6
      j7 := changeData (by decide) (by unfold scale7; positivity) p.j7 t.at7 t.first7
      j8 := changeData (by decide) (by unfold scale8; positivity) p.j8 t.at8 t.first8
      floorR := h.ordinary
      floor5 := h.atFive
      floorG := h.formations
      floorJ := h.firsts }
  exact ⟨r,rfl⟩

end
end HeapBounds.Truncation
