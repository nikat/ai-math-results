import MSSC.PackMapBudget

/-! No score table is required from the caller. The seven recipes
select positive integer weights, a fixed local map and a variable
outer map. One matrix is enough for all widths. -/
namespace MSSC.Edition2.Profile
open Binary RAM.Flow

theorem weight_pos (D : Design) (valid : D ∈ designs) :
    0 < (recipe D).localA ∧ 0 < (recipe D).localB ∧
      0 < (recipe D).nearA ∧ 0 < (recipe D).nearB := by
  simp only [designs,List.mem_cons,List.not_mem_nil,or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

def prefixZone (D : Design) (valid : D ∈ designs) (N i l j : Nat) : Zone :=
  ⟨zoneI D N i l j,zoneJ D N i l j,zoneL D N i l j,scale,outerU D i l j,outerV D i l j,
    by decide,
    by unfold outerU; split; exact (weight_pos D valid).2.2.1; decide,
    by unfold outerV; split; exact (weight_pos D valid).2.2.2; decide⟩

def letterZone (D : Design) (valid : D ∈ designs) (N : Nat) : Zone :=
  ⟨N*(recipe D).z1,N*(recipe D).z2,N*(recipe D).z3,scale,
    (recipe D).localA,(recipe D).localB,by decide,
    (weight_pos D valid).1,(weight_pos D valid).2.1⟩

def addressWord (D : Design) (valid : D ∈ designs) (N i l j : Nat) :=
  (prefixZone D valid N i l j).packed (letterZone D valid N)
    (N*(recipe D).r) (copies D N i l j) (width D i l j)

def price (D : Design) (N i l j : Nat) :=
  2^(width D i l j + pool D N (N*(recipe D).r) i l j)

theorem address_word_bound (D : Design) (valid : D ∈ designs) (N i l j : Nat) :
    addressWord D valid N i l j < 2^(pool D N (N*(recipe D).r) i l j*width D i l j) :=
  mixed_bound ..

theorem address_guarantee (D : Design) (valid : D ∈ designs) (N i l j u : Nat)
    (le : u ≤ width D i l j) :
    let z := prefixZone D valid N i l j
    let w := letterZone D valid N
    let r := N*(recipe D).r
    let b := copies D N i l j
    let A := image (w:=z.n+r*b) (t:=u) (addressWord D valid N i l j)
    A (Mask.zeroAddr u) = Mask.zeroAddr (z.n+r*b) ∧
    (∀ x y, A (Mask.translate x y) = Mask.translate (A x) (A y)) ∧
    z.M.Charge (w.localM r) b A ∧ z.L.Charge (w.localL r) b A ∧
    z.R.Charge (w.localR r) b A ∧ z.K.Charge (Cost.constant r) b A :=
  Zone.charges _ _ _ _ _ _ le

variable {I : Type} {S : Scope I} {i l j : I → Nat}

theorem address_program (D : Design) (valid : D ∈ designs) (N : Nat)
    (x : Reads S i) (y : Reads S l) (z : Reads S j)
    (size : Poly S.n (fun a => i a+l a+j a)) :
    Scan S (fun a => ↑(addressWord D valid N (i a) (l a) (j a)))
      (fun a => price D N (i a) (l a) (j a)) :=
  let w := letterZone D valid N
  let r := N*(recipe D).r
  compute_columns D N (w.localM r).score (w.localL r).score (w.localR r).score x y z size

end MSSC.Edition2.Profile
