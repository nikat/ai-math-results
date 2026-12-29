import HeapBounds.PrefixMarginal
import HeapBounds.Conserve31

/-!
# Ten concrete sources of continuation prices

Each source supplies its whole distribution before the next visit.
The same linear expectation evaluates all words at that source.
A word extension adds at most twenty comparisons and the completion
can change by at most thirty-seven.
-/
namespace HeapBounds.Truncation.Concrete.Boundary
open TermCheck.PrefixData Guard.Prefix
noncomputable section

set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def plainCost (d : Dist layer5.S) (w : Guard.Word) :=
  d.eval fun x => run5.quote x w

theorem extension (d : Dist layer5.S) (w : Guard.Word) :
    |delta (plainCost d) w| ≤ 57 := by
  induction w using List.reverseRecOn with
  | nil => simp [delta]
  | append_singleton w a _ =>
    rw [delta,List.dropLast_concat,plainCost,plainCost,← d.sub]
    apply abs_le.mpr
    suffices h : ∀ x, run5.quote x (w ++ [a]) - run5.quote x w ∈ Set.Icc (-57:ℝ) 57 from
      d.bounds h
    intro x
    have h := run5.extra (w.map letter) (letter a) x
    have c := run5.complete (w.map letter) x
    have e := run5.complete (w.map letter ++ [letter a]) x
    simp only [Set.mem_Icc,Machine.quote,List.map_append,List.map_cons,List.map_nil] at *
    norm_num at h c e
    constructor <;> linarith

def sourceFee (d : Dist layer5.S) : Fee :=
  ⟨plainCost d,fun w => (extension d w).trans (by norm_num)⟩

def orientedX := thirtyOne.oriented classX default63
def directedY := (law63.given highPrefix).map (asKnown layer5 default63)
def orientedV := thirtyOne.oriented pool5 default63

def inputs : Source → Dist layer5.S
  | .oriented => orientedX.map Sum.inl
  | .directed => directedY.map Sum.inl
  | .low => classX
  | .nine => classZ
  | .safe => law63.given unreserved
  | .left0 => (orientedV.given (fun x => exposureClass x == 0)).map Sum.inl
  | .left1 => (orientedV.given (fun x => exposureClass x == 1)).map Sum.inl
  | .right0 => (high5.given (fun x => losingClass x == 0)).map Sum.inl
  | .right1 => (high5.given (fun x => losingClass x == 1)).map Sum.inl
  | .pool => pool5

def charges : Book := fun s => sourceFee (inputs s)

theorem product_left {S T : Type} (d : Dist S) (e : Dist T) (f : S → ℝ) :
    (d.prod e).eval (fun x => f x.1) = d.eval f := by
  simp only [Dist.prod,Dist.bind,Dist.map,Dist.const]

theorem product_right {S T : Type} (d : Dist S) (e : Dist T) (f : T → ℝ) :
    (d.prod e).eval (fun x => f x.2) = e.eval f := by
  simp only [Dist.prod,Dist.bind,Dist.map,Dist.const]

theorem sealed5 : IsEmpty layer5.Pending := ⟨fun z => Empty.elim z⟩

theorem guard_left :
    layer5.selectedPrice sealed5 guard6 false = (charges .oriented).price := by
  funext w
  exact product_left orientedX directedY (fun x => run5.quote (.inl x) w)

theorem guard_right :
    layer5.selectedPrice sealed5 guard6 true = (charges .directed).price := by
  funext w
  exact product_right orientedX directedY (fun x => run5.quote (.inl x) w)

theorem formationLeft_price :
    formationLeft charges = plainCost left5 := by
  have co : 1 - leftWeight.val = Pricing.z/Pricing.u := by
    norm_num [leftWeight,Pricing.x,Pricing.y,Pricing.z,Pricing.u]
  funext w
  change _ = leftWeight.val * plainCost classX w + (1-leftWeight.val)*plainCost classZ w
  rw [co]
  rfl

def scoreX (x : layer5.S) := unreserved x && decide (score63 x ≤ 8)
def scoreZ (x : layer5.S) := unreserved x && decide (score63 x = 9)
def scoreV (x : layer5.S) := unreserved x && decide (9 < score63 x)

theorem scores (x : layer5.S) :
    Dist.indicator unreserved x =
      Dist.indicator scoreX x + Dist.indicator scoreZ x + Dist.indicator scoreV x := by
  by_cases h : unreserved x = true
  · rcases lt_trichotomy (score63 x) 9 with hl|he|hg
    · have h₁ : score63 x ≤ 8 := by omega
      simp [Dist.indicator,scoreX,scoreZ,scoreV,h,hl.ne,h₁,not_lt.mpr hl.le]
    · simp [Dist.indicator,scoreX,scoreZ,scoreV,h,he]
    · have h₁ : ¬score63 x ≤ 8 := by omega
      simp [Dist.indicator,scoreX,scoreZ,scoreV,h,hg.ne',h₁,hg]
  · simp [Dist.indicator,scoreX,scoreZ,scoreV,h]

theorem score_mass :
    law63.probability unreserved =
      law63.probability scoreX + law63.probability scoreZ + law63.probability scoreV := by
  unfold Dist.probability
  rw [← Dist.add,← Dist.add]
  exact congrArg law63.eval (funext scores)

theorem formationRight_price (hx : law63.probability scoreX = Pricing.x)
    (hz : law63.probability scoreZ = Pricing.z)
    (ht : law63.probability unreserved = Pricing.t) :
    formationRight charges = plainCost pool5 := by
  have hv : law63.probability scoreV = Pricing.v := by
    have a := score_mass
    rw [ht,hx,hz] at a
    unfold Pricing.v
    linarith
  have hs : 0 < Pricing.v := by norm_num [Pricing.v,Pricing.t,Pricing.x,Pricing.z]
  have hp : 0 < law63.probability scoreX := by rw [hx]; norm_num [Pricing.x]
  have hq : 0 < law63.probability scoreZ := by rw [hz]; norm_num [Pricing.z]
  have hr : 0 < law63.probability scoreV := hv.symm ▸ hs
  have hu : 0 < law63.probability unreserved := by rw [ht]; norm_num [Pricing.t]
  funext w
  let f := fun x => run5.quote x w
  have e : (law63.given unreserved).eval f * Pricing.t =
      classX.eval f * Pricing.x + classZ.eval f * Pricing.z + pool5.eval f * Pricing.v := by
    change _ = (law63.given scoreX).eval f * _ +
      (law63.given scoreZ).eval f * _ + (law63.given scoreV).eval f * _
    rw [← ht,← hx,← hz,← hv,Dist.given_eval _ _ hu,Dist.given_eval _ _ hp,
      Dist.given_eval _ _ hq,Dist.given_eval _ _ hr,← Dist.add,← Dist.add]
    apply congrArg law63.eval
    funext x
    erw [scores,add_mul,add_mul]
  change Pricing.t / Pricing.v * (law63.given unreserved).eval f +
    1 * (-Pricing.x/Pricing.v * classX.eval f + -Pricing.z/Pricing.v * classZ.eval f)
    = pool5.eval f
  field_simp
  linarith

end
end HeapBounds.Truncation.Concrete.Boundary

#print axioms HeapBounds.Truncation.Concrete.Boundary.extension
#print axioms HeapBounds.Truncation.Concrete.Boundary.guard_left
#print axioms HeapBounds.Truncation.Concrete.Boundary.formationLeft_price

#print axioms HeapBounds.Truncation.Concrete.Boundary.formationRight_price
