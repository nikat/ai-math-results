import HeapBounds.SortingMatrix

/-! Realize a finite table of two kinds of pairs as a bijective
assignment of actual copies. Copies carrying the same state are
interchangeable for this operation. -/
namespace HeapBounds.Inventory.Lower.Sorting
open Filter Topology Finset
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option Elab.async false

structure Deck (α : Type) where
  quota : Bool → α → α → ℕ
  spare : α → ℕ

namespace Deck
variable {α ι : Type} (d : Deck α)

abbrev Main := Σ t : Bool × α × α, Fin (d.quota t.1 t.2.1 t.2.2)
abbrev Loose := Σ x : α, Fin (d.spare x)
abbrev Seats := d.Main × Bool ⊕ d.Loose

abbrev name : d.Seats → α
  | .inl (t,b) => if b then t.1.2.1 else t.1.2.2
  | .inr x => x.1

variable [Fintype α] [DecidableEq α]

def need (i : α) :=
  (∑ p, ∑ j, (d.quota p i j + d.quota p j i)) + d.spare i

theorem census (i : α) : Fintype.card {x // d.name x = i} = d.need i := by
  have a : Fintype.card {x // d.name x = i} = ∑ x, if d.name x = i then 1 else 0 := by
    rw [Fintype.card_subtype,sum_boole,Nat.cast_id]
  rw [a,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_sigma,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type,Fintype.sum_bool,name,
    ↓reduceIte,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_add,mul_ite,mul_one,mul_zero]
  simp only [sum_add_distrib,need,Fintype.sum_bool]
  have e : (∑ x, ∑ _ : Fin (d.spare x), if x = i then (1:ℕ) else 0) = d.spare i := by
    rw [sum_eq_single i] <;> simp_all
  rw [e]
  simp
  omega

variable [Fintype ι] (rows : ι → α)

def Fits := ∀ i, Fintype.card {x // rows x = i} = d.need i

def place (h : d.Fits rows) : d.Seats ≃ ι :=
  (Equiv.sigmaFiberEquiv d.name).symm.trans <|
    (Equiv.sigmaCongrRight (fun i =>
      Fintype.equivOfCardEq ((d.census i).trans (h i).symm))).trans <|
      Equiv.sigmaFiberEquiv rows

theorem placed (h : d.Fits rows) (x : d.Seats) : rows (d.place rows h x) = d.name x :=
  (Fintype.equivOfCardEq ((d.census (d.name x)).trans (h (d.name x)).symm) ⟨x,rfl⟩).2

abbrev Last := Fin (Fintype.card d.Loose / 2)
abbrev Slots := d.Main ⊕ d.Last

def close (h : d.Fits rows) (he : Even (Fintype.card ι)) : d.Last × Bool ≃ d.Loose :=
  Fintype.equivOfCardEq (by
    have a := Fintype.card_congr (d.place rows h)
    rw [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool] at a
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]
    rw [Nat.even_iff] at he
    omega)

/-- Every active row is used exactly once, including leftover copies. -/
def arrange (h : d.Fits rows) (he : Even (Fintype.card ι)) : d.Slots × Bool ≃ ι :=
  (Equiv.sumProdDistrib _ _ _).trans <|
    (Equiv.sumCongr (Equiv.refl _) (d.close rows h he)).trans (d.place rows h)

theorem arranged (h : d.Fits rows) (he : Even (Fintype.card ι)) (t : d.Main) :
    rows (d.arrange rows h he (.inl t,true)) = t.1.2.1 ∧
    rows (d.arrange rows h he (.inl t,false)) = t.1.2.2 :=
  ⟨d.placed rows h (.inl (t,true)),d.placed rows h (.inl (t,false))⟩

theorem size (h : d.Fits rows) (he : Even (Fintype.card ι)) :
    Fintype.card d.Slots * 2 = Fintype.card ι := by
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_congr (d.arrange rows h he)

end Deck

end
end HeapBounds.Inventory.Lower.Sorting
