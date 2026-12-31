import MSSC.DonorRead
import MSSC.DonorOrbit
import MSSC.DonorProduct

/-! A pointwise test for the coefficient at a translated row. Only
the prefix sees the shift. The suffix sees a disjoint union. -/
namespace MSSC.RAM.Flow.DonorK
open Covering Covering.Bundle Mixed ExactFilter

variable {n : Nat} (p : Part n) (β k : Nat) (f g h : Table n) (i V : Nat)
    (l : Join.Label n) (γ : Mask.Addr (p.stage i).D.bits)

def putPair (c : Source (p.stage i).D) : Source (p.stage i).D × Index n :=
  ((c.1,shifted (p.stage i).D l.1 γ c),c.2)

def accept (w : Source (p.stage i).D × Index n) :=
  decide (w.2 ∈ rights p.plan p.field l) && (p.stage i).D.valid w.1.2 &&
    decide (w.1.2 = shifted (p.stage i).D l.1 γ (w.1.1,w.2))

def Matches (x : Source (p.stage i).D) (y : Index n) : Prop :=
  (p.stage i).D.valid x.2 = true ∧ y ∈ p.plan.js ∧
  (∀ j, p.field j = true → bitsOf y j = bitsOf l.2 j) ∧
  (∀ j, p.field j = true →
    bitsOf x.2 j = pivotBit (p.stage i).D (Mask.translate γ x.1) l j) ∧
  (∀ j, p.field j = false → (bitsOf x.2 j && bitsOf y j) = false ∧
    (bitsOf x.2 j || bitsOf y j) = bitsOf l.1 j)

theorem all_addresses {d : Nat} (a : Mask.Addr d) : a ∈ addresses d := by
  induction a with
  | nil => simp [addresses]
  | cons b a ih =>
    rw [addresses,List.mem_append]
    cases b
    · exact .inl (List.mem_map_of_mem ih)
    · exact .inr (List.mem_map_of_mem ih)

theorem accept_iff (hl : l ∈ p.plan.cellKeys p.field) (x : Source (p.stage i).D) (y : Index n) :
    accept p i l γ (x,y) = true ↔ Matches p i l γ x y := by
  have support : ∀ a j, (p.stage i).D.D a j = true → p.field j = true :=
    fun _ _ h => (Bool.and_eq_true _ _ |>.mp h).1
  have split (v : Valid l.1 y) (r : ∀ j, p.field j = true → bitsOf y j = bitsOf l.2 j) :=
    first_pivot_iff (p.stage i).D γ x.1 v r support x.2
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq,mem_rights_js _ _ _ hl,
    shifted,← first_pivot]
  constructor
  · rintro ⟨⟨⟨v,r,layer⟩,ok⟩,eq⟩
    exact ⟨ok,layer,r,(split v r).mp eq⟩
  · rintro ⟨ok,layer,r,left,right⟩
    have valid : Valid l.1 y := by
      apply (Join.valid_bits _ _).mpr
      intro j hj
      cases hF : p.field j with
      | true => exact ((p.plan.fiber_key hl).2 j ((r j hF).symm.trans hj)).2
      | false => rw [←(right j hF).2,hj,Bool.or_true]
    exact ⟨⟨⟨valid,r,layer⟩,ok⟩,(split valid r).mpr ⟨left,right⟩⟩

theorem sources_nodup : (sources p i l γ).Nodup :=
  List.filter_sublist.nodup (product_nodup (addresses_nodup _) (rights_nodup ..))

theorem accept_source (x : Source (p.stage i).D) (y : Index n) :
    accept p i l γ (x,y) = true ↔ ∃ c ∈ sources p i l γ, putPair p i l γ c = (x,y) := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hr,valid⟩,eq⟩
    refine ⟨(x.1,y),(mem_sources ..).mpr ⟨all_addresses _,hr,?_⟩,
      Prod.ext (Prod.ext rfl eq.symm) rfl⟩
    rw [←eq]
    exact valid
  · rintro ⟨c,hc,eq⟩
    obtain ⟨_,hr,valid⟩ := (mem_sources ..).mp hc
    cases eq
    exact ⟨⟨hr,valid⟩,rfl⟩

end MSSC.RAM.Flow.DonorK
