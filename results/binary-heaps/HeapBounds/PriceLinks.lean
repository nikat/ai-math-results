import HeapBounds.Ancestors
import HeapBounds.Survive
import HeapBounds.ScoreClasses
import HeapBounds.ReflectComplete

/-!
# Concrete identification of all six signed price expansions

The verified score probabilities determine the right pool. The merged classes
at the first visit to 127 keys also use the four input frequencies of
the joint test. No identities for the signed word tables are assumed.
-/
namespace HeapBounds.Truncation.Concrete.Boundary
open TermCheck.PrefixData TermCheck.PrefixData.Reflect
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem agree {f g : Guard.Price} (h : Apart f g) : Aligned f g := by
  obtain ⟨c,h⟩ := h
  intro w
  rw [h,h]
  ring

theorem coord {n v c p : ℕ} (a : Level n v c p) (ne : IsEmpty a.Pending)
    (x y : Dist a.Known) {f g : Guard.Price} (h : Apart (a.G ne (x.map Sum.inl)) f)
    (k : Apart (a.G ne (y.map Sum.inl)) g) :
    Paired a ne (x.prod y) f g := by
  have left : a.selectedPrice ne (x.prod y) false = a.G ne (x.map Sum.inl) := by
    funext w
    exact product_left _ _ (fun z => a.pay ne (.inl z) w)
  have right : a.selectedPrice ne (x.prod y) true = a.G ne (y.map Sum.inl) := by
    funext w
    exact product_right _ _ (fun z => a.pay ne (.inl z) w)
  unfold Paired
  rw [left,right]
  exact ⟨agree h,agree k⟩

theorem linkPrices : PriceLinks := by
  have hv : 0 < law63.probability scoreV := by
    rw [scoreV_probability]
    norm_num [Pricing.v,Pricing.t,Pricing.x,Pricing.z]
  have pl : Apart (layer5.G sealed5 left5) (formationLeft charges) := by
    rw [formationLeft_price]
    exact Apart.same _
  have pr : Apart (layer5.G sealed5 pool5) (formationRight charges) := by
    rw [formationRight_exact]
    exact Apart.same _
  have pv : Apart (layer5.G sealed5 pool5) (charges .pool).price := Apart.same _
  have l := layer5.project_left sealed5 (by decide) pl
  have r := layer5.project_open sealed5 (by decide) pr (pool5_high hv)
  have q := layer5.project_open sealed5 (by decide) pv (pool5_high hv)
  have u := layer6.project_left sealed6 (by decide) (d := left6) l.joint
  have v := layer6.project_open sealed6 (by decide) (d := pool6) q.joint pool6_high
  constructor
  · exact coord layer6 sealed6 _ _ (l.oriented default127)
      (layer5.project_right sealed5 (by decide) pr)
  · exact coord layer7 sealed7 _ _ (u.oriented default255)
      (layer6.project_right sealed6 (by decide) (d := pool6) r.joint)
  · exact coord layer6 sealed6 _ _ (q.oriented default127) (q.high default127)
  · exact coord layer7 sealed7 _ _ (v.oriented default255) (v.high default255)

theorem concrete_expansions (hv : VisitClasses) :
    Expansions kernels charges := linkPrices.expansions hv

end
end HeapBounds.Truncation.Concrete.Boundary

#print axioms HeapBounds.Truncation.Concrete.Boundary.concrete_expansions
